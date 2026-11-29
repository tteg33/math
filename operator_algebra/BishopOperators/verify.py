#!/usr/bin/env python3
"""Build this source release, check its public theorems, and replay local modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parent
PACKAGE = tomllib.loads((ROOT / "lakefile.toml").read_text())["name"]
RUN = ROOT / "verification/run"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENV = {**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1",
       "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "1")}


def run(command, log):
    print("+ " + " ".join(command), flush=True)
    with (RUN / log).open("w") as output:
        process = subprocess.Popen(command, cwd=ROOT, env=ENV, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True)
        for line in process.stdout:
            output.write(line)
            print(line, end="", flush=True)
        if process.wait():
            raise SystemExit(f"Failed: {log}")


def local_sources(root):
    """Inventory this release and each local Lake dependency under its shipped path."""
    inputs = {}
    modules = {}
    pending = [(root, set())]
    visited = set()
    while pending:
        project, ancestors = pending.pop()
        real = project.resolve()
        if real in ancestors:
            raise SystemExit(f"Cyclic local dependency at {project.relative_to(root)}")
        if project in visited:
            continue
        visited.add(project)
        config = tomllib.loads((project / "lakefile.toml").read_text())
        for dep in config.get("require", []):
            if "path" in dep:
                pending.append((project / dep["path"], ancestors | {real}))

        sources = []
        for directory, dirs, files in os.walk(project):
            dirs[:] = [name for name in dirs if not name.startswith(".")
                       and name not in {"vendor", "verification", "__pycache__", "build", "dist"}]
            sources.extend(Path(directory) / name for name in files if name.endswith(".lean"))

        controls = [project / name for name in
                    ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "verify.py")]
        workflows = (project / ".github/workflows").glob("*.y*ml")
        replay_drivers = (project / "verification/tools").glob("*.lean")
        for path in [*sources, *controls, *workflows, *replay_drivers]:
            if path.is_file():
                inputs[path.relative_to(root).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sources:
            relative = path.relative_to(project)
            if relative.as_posix() in {"Audit.lean", "lakefile.lean"}:
                continue
            module = ".".join(relative.with_suffix("").parts)
            name = path.relative_to(root).as_posix()
            previous = modules.get(module)
            if previous and inputs[previous] != inputs[name]:
                raise SystemExit(f"Conflicting sources for {module}:\n"
                                 f"  {inputs[previous]}  {previous}\n  {inputs[name]}  {name}")
            modules[module] = name
    return inputs, modules


def write_manifest(inputs, destination):
    with destination.open("w", encoding="utf-8", newline="\n") as out:
        for name, digest in sorted(inputs.items()):
            out.write(f"{digest}  {name}\n")


def fetch_cache(inputs):
    modules = set()
    for name in inputs:
        if name.endswith(".lean"):
            modules.update(re.findall(r"^(?:(?:public|private) )?import (Mathlib(?:\.[\w.]+)?)\b",
                                      (ROOT / name).read_text(), re.MULTILINE))
    run(["lake", "exe", "cache", "get", *sorted(modules)], "cache.log")


def check_replay(expected, log):
    seen = set(re.findall(r"^replaying (\S+)$", log.read_text(), re.MULTILINE))
    missing = sorted(set(expected) - seen)
    if missing:
        raise SystemExit("Missing kernel replay for " + ", ".join(missing))
    print(f"Confirmed kernel replay for all {len(expected)} shipped library modules.")


def check_audit():
    output = (RUN / "audit.log").read_text()
    targets = re.findall(r"^#print axioms ([\w.]+)$", (ROOT / "Audit.lean").read_text(), re.M)
    if not targets:
        raise SystemExit("No theorem listed in Audit.lean")
    for target in targets:
        prefix = re.escape("'" + target + "' ")
        empty = re.search(prefix + r"does not depend on any axioms", output)
        found = re.search(prefix + r"depends on axioms:\s*\[([^\]]*)\]", output)
        if empty:
            continue
        if not found:
            raise SystemExit(f"Missing axiom report for {target}")
        axioms = {x.strip() for x in found[1].split(",") if x.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected axioms for {target}: {axioms - ALLOWED_AXIOMS}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch the relevant mathlib binary cache")
    parser.add_argument("--fresh", action="store_true", help="also replay the entire transitive import closure")
    parser.add_argument("--fresh-main", action="store_true",
                        help="replay the interval Bishop theorem and its imports in an empty environment")
    parser.add_argument("--fresh-trace", action="store_true",
                        help="replay the canonical upper-half-plane theorem and its imports in an empty environment")
    args = parser.parse_args()
    if args.fresh_main and PACKAGE != "BishopOperators":
        parser.error("--fresh-main selects BishopOperators.IrrationalInterval in the Bishop package")
    if args.fresh_trace and PACKAGE != "BishopOperators":
        parser.error("--fresh-trace selects the canonical projection theorem in the Bishop package")
    RUN.mkdir(parents=True, exist_ok=True)
    inputs, modules = local_sources(ROOT)
    write_manifest(inputs, RUN / "inputs.sha256")
    print(f"Recorded {len(inputs)} input digests in verification/run/inputs.sha256.", flush=True)
    run(["lake", "env", "lean", "--version"], "toolchain.log")
    if args.cache:
        fetch_cache(inputs)
    run(["lake", "build"], "build.log")
    run(["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"], "audit.log")
    check_audit()
    local_packages = [PACKAGE, "OAI"]
    if PACKAGE == "BishopOperators":
        local_packages.append("HaagerupSchultz")
    run(["lake", "env", "leanchecker", "--verbose", *local_packages], "replay.log")
    check_replay(modules, RUN / "replay.log")
    if args.fresh:
        run(["lake", "env", "leanchecker", "--fresh", "--verbose", PACKAGE], "fresh.log")
    if args.fresh_main:
        run(["lake", "env", "leanchecker", "--fresh", "--verbose", "BishopOperators.IrrationalInterval"],
            "fresh-main.log")
    if args.fresh_trace:
        run(["lake", "env", "leanchecker", "--fresh", "--verbose", "BishopOperators.BishopUpperHalfPlaneDescent"],
            "fresh-trace.log")
    if local_sources(ROOT)[0] != inputs:
        raise SystemExit("Verification inputs changed during this run. Run the verifier again.")
    print(f"Verified {PACKAGE}.")
