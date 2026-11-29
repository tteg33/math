/- Three lemmas from openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
lean/OAI/Analysis/IrrationalRotation/Spectral/SpectralNaturality.lean.
Released under the Apache License 2.0 (vendor/OpenAIFields/LICENSE).
This excerpt drops unrelated declarations and replaces the import. -/
import OAI.Analysis.IrrationalRotation.Model.Spectral

namespace BishopOperators.Upstream

noncomputable section
open scoped CStarAlgebra

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

lemma regularizedNormSquare_spectrum_pos (a : A) (ε : ℝ) (hε : 0 < ε) :
    ∀ x ∈ spectrum ℝ (star a * a + ε • (1 : A)), 0 < x := by
  intro x hx
  rw [← Algebra.algebraMap_eq_smul_one, ← spectrum.add_singleton_eq] at hx
  obtain ⟨y, hy, t, ht, rfl⟩ := Set.mem_add.mp hx
  have ht' : t = ε := Set.mem_singleton_iff.mp ht
  subst t
  linarith [spectrum_star_mul_self_nonneg y hy]

lemma regularizedLog_map (φ : A →⋆ₐ[ℂ] B) (a : A) (ε : ℝ) (hε : 0 < ε) :
    φ (CFC.log (star a * a + ε • (1 : A))) =
      CFC.log (star (φ a) * φ a + ε • (1 : B)) := by
  have hp := regularizedNormSquare_spectrum_pos a ε hε
  have hc : ContinuousOn Real.log (spectrum ℝ (star a * a + ε • (1 : A))) := by
    apply Real.continuousOn_log.mono
    intro x hx
    exact ne_of_gt (hp x hx)
  have hs : IsSelfAdjoint (star a * a + ε • (1 : A)) := by
    simp [IsSelfAdjoint]
  have hφs : IsSelfAdjoint (φ (star a * a + ε • (1 : A))) := by
    change star (φ _) = φ _
    rw [← map_star, hs.star_eq]
  have hsmul : φ (ε • (1 : A)) = ε • (1 : B) := by
    calc
      φ (ε • (1 : A)) = ε • φ 1 := φ.toAlgHom.map_smul_of_tower ε 1
      _ = ε • (1 : B) := by rw [map_one]
  rw [CFC.log, φ.map_cfc Real.log _ hc (by fun_prop) hs hφs]
  simp only [map_add, map_mul, map_star, hsmul, CFC.log]

lemma regularizedLog_complex (z : ℂ) (ε : ℝ) :
    CFC.log (star z * z + ε • (1 : ℂ)) =
      (Real.log (‖z‖ ^ 2 + ε) : ℂ) := by
  have h : star z * z + ε • (1 : ℂ) =
      algebraMap ℝ ℂ (‖z‖ ^ 2 + ε) := by
    simp only [Complex.star_def, Complex.conj_mul', Complex.real_smul, mul_one,
      Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_pow]
  rw [h, CFC.log_algebraMap]
  rfl

end

end BishopOperators.Upstream
