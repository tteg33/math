# Riemannian symmetric graphs and abelian Cayley graphs

These two working notes study what can be decided from a graph’s adjacency matrix. The starting point is Sirawit Pongnakintr’s [*Riemannian Symmetric Graphs*, v2](https://hexagonmath.org/pdf/2611.01261v2), which leaves open whether recognizing a full system of compatible vertex and edge reflections is NP-hard or admits a quasipolynomial algorithm.

## Results extending the Hexagon paper

- **Recognition from adjacency.** Hexagon obtains a $2^{O((\log n)^4)}$ algorithm with a supplied binary chart. We obtain the same bound from adjacency alone on connected vertex-transitive graphs whose full automorphism group has abelian vertex stabilizers (Theorem 79). On this class, the Satisfiability Hypothesis rules out replacing the exponent $4$ by $4-\varepsilon$ for any fixed $0<\varepsilon<4$. For arbitrary graphs on $n$ vertices, we give a deterministic $2^{O(\sqrt{n}(\log n)^{3/2})}$ algorithm (Theorem 61).
- **Hardness with compatibility.** Hexagon proves NP-completeness for the two local reflection tests separately. We prove that finding a compatible family of vertex reflections is NP-complete even on connected vertex-transitive graphs supplied with a compatible family of edge reflections (Theorem 102). Full recognition additionally requires the two families to respect one another under conjugation.

## An NP-complete problem from the Diophantine construction

**RSG completion (Theorem 25).** Given the full adjacency rows of the first $t$ vertices, can we choose the edges among the remaining vertices so that the completed graph admits a full RSG system? We prove this problem NP-complete by reduction from **3-PARTITION**, even when every possible completion is connected.

The question arose because our Diophantine proof prescribes two rows and treats the remaining edges as part of the witness. The NP-completeness theorem allows $t$ to vary with the input. Ordinary RSG recognition takes a fully specified graph, and its NP-hardness remains open.

[Read the RSG recognition note (PDF)](./RSG_Recognition_Research.pdf)

## Related abelian Cayley problem

An abelian Cayley representation exists exactly when the graph’s automorphism group contains a regular abelian subgroup. The second note describes a reduction from 3-SAT taking $2^{s^{1/3+o(1)}}$ time, where $s$ counts variables plus clauses. Both outcomes are connected, bipartite, vertex-transitive graphs. Polynomial-time many-one NP-hardness remains open for both recognition problems on explicitly given graphs.

[Read the abelian Cayley recognition note (PDF)](./Abelian_Cayley_Recognition.pdf)
