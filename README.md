# Diffusion algebras in Lean 4

This project formalizes the PBW theorems, the rate classification, the blending construction, and the matrix-product balance identities in two papers on diffusion algebras.

- A. P. Isaev, P. N. Pyatov and V. Rittenberg, *Diffusion algebras*, Journal of Physics A 34 (2001), 5815–5834. [arXiv v2](https://arxiv.org/abs/cond-mat/0103603v2) · [Journal version](https://doi.org/10.1088/0305-4470/34/29/306)
- P. N. Pyatov and R. Twarock, *Construction of Diffusion Algebras*, Journal of Mathematical Physics 43 (2002), 3268–3279. [arXiv v1](https://arxiv.org/abs/math/0202068v1) · [Journal version](https://doi.org/10.1063/1.1473220)


AI assistance was provided by OpenAI's ChatGPT.

## Results selected for Palomar

The nine declarations selected in `comparator.json` establish the ordered PBW basis criterion for finite ordered alphabets over a field with nonzero forward rates, the five-family classification in characteristic zero, reconstruction by canonical blending, and the PBW criterion for blending compatible blocks. They also cover both quadratic extensions (5.1)–(5.2) and the corrected commutator identity (A.5).

One theorem in the selection certifies that the same four-generator table with all forward rates equal to 1, all reverse rates equal to 0, and source coefficients `(0, 1, 0, 0)` satisfies the stochastic rate conditions, has an ordered PBW basis, and lies outside the displayed Appendix B families under admissible relabeling, reflection, and specialization of source coefficients to zero. The comparison concerns defining rate tables with distinguished ordered generators.

## Isaev, Pyatov and Rittenberg (2001)

| Source | Modules | Formalized results |
| --- | --- | --- |
| §1 | `Presentation`, `DefectAndBoundary`, `BraKet`, `MatrixProductStates`, `StationaryUniqueness`, `PeriodicStationary`, `RegularRepresentation` | Quotient presentation, matrix-product balance with general auxiliary operators on the ring and open chain, scalar reduction (1.9)–(1.12), stationarity for the finite ring transition matrix, equality of normalized weights under irreducibility, and a faithful infinite-dimensional regular representation for a nonempty PBW alphabet. |
| §2 | `Diamond`, `Overlap`, `WordReduction`, `DiamondPBW` | Exact cubic coefficient difference, termination, coherence of contextual rewrites, and the equivalence between the six equations (2.5)–(2.10) and the ordered PBW basis. |
| §3 | `ThreeGenerators`, `Restrictions`, `ChangesOfGenerators`, `AIIShift`, `TypeCShift`, `TypeCTraces`, `DegenerateC` | The rate classification for all eight source patterns, the pure A(I) rescaling, the fractional A(II) transformation, the C-to-D translation and its converse, and trace vanishing in the mixed sectors of (3.17) for stochastic rates. When both rates of the inactive pair vanish in (3.16), the ordered words fail to span. |
| §4 | `FamiliesAB`, `FamiliesCD`, `ConstructionClassification`, `SingleSourceStar` | All seven families (4.1)–(4.7), the canonical blending classification proved in the sequel, and the singleton-block blend (4.9)–(4.10). |
| §5 | `Generalizations`, `SquareRelations`, `SquarePBW` | The universal property of the exact equations (5.1)–(5.2), and PBW bases of both algebras for arbitrary square coefficient. The proof uses a decreasing weight on words, disjoint and overlapping first rewrites, and a normal form on every word. |
| Appendix A | `Examples`, `AppendixMore`, `MatrixProductStates` | Scalar representations and sector weights (A.1)–(A.4), the corrected commutator identity (A.5), the cycle conditions for (A.6)–(A.7) and (A.10)–(A.11), and the quotient (A.8)–(A.9). |
| Appendix B | `FourGenerators`, `AppendixMore`, `AppendixBCompleteness`, `TwoActiveFour` | Diamond compatibility of the displayed relations in the eighteen numbered families, admissible stochastic representatives, and the shift from (B.9) to (B.10). The four-generator criterion applies over characteristic-zero fields with nonzero forward rates. A PBW table with an interior sole source gives a counterexample to exhaustiveness of the printed list as ordered rate presentations. |

## Pyatov and Twarock (2002)

| Source | Modules | Formalized results |
| --- | --- | --- |
| §2 | `ThreeGenerators`, `DiamondPBW` | The three-generator cases and their equivalence to PBW under forward nonvanishing. |
| §3.1–3.2 | `Blending`, `CanonicalBlocks`, `ActiveCore`, `AIMixed`, `BlendingNecessity` | Canonical inactive connected components, their connectivity under restriction, the two active cores, and the mixed-rate profiles of the S and T blocks in Lemma 3.4. |
| §3.3, Theorem 3.5 | `ConstructionClassification` | The equivalence between the full equations (31)–(35) in canonical signed-rate coordinates and the PBW property. |
| §3.3, (36) and changes of generators | `PositiveBlending`, `ChangesOfGenerators`, `TypeCShift` | The extremal position of outer T blocks under stochastic rates, rescalings, permutations, the mirror anti-isomorphism, and translation of the active C generator. |
| §3.4, Theorem 3.6 | `Blending`, `CanonicalBlocks`, `ConstructionClassification` | Construct a PBW blend of compatible blocks, verify the cross-block product relation (38), and reconstruct every diffusion table from restrictions to its canonical blocks. |

The PBW criterion is proved for a finite ordered alphabet over a field with nonzero forward rates. The five-family classification uses characteristic zero. The matrix-product balances require auxiliary relations and suitable trace or boundary data. Probability normalization requires nonnegative weights with a positive partition sum. The normalized ring law is unique under irreducibility. Section 5's general questions about compatible boundaries, physically meaningful non-PBW examples, and the connection to quantum Lie and reaction-diffusion algebras remain outside the formalized scope. The formalized claims about (5.1)–(5.2) concern the displayed presentations and their PBW bases.

The project proves the instance of Bergman's Diamond Lemma used by both articles directly by induction on words. The construction theorem of the second paper then uses the formalized three-generator classification of the first paper.

## Source corrections

- In the 2001 preprint, the coefficient of the first generator in (2.4) is printed with a factor `xα xβ`. The cubic calculation gives `xβ xγ`, as in (2.8). In (A.5), the third term inside the parentheses is `x₂ g₁₀ D₁D₀`. A rational PBW example refutes the printed identity before the specialization (A.2).
- The type D relation uses the reversed product on the reverse-rate term as in (1.11). The indexing in (4.4) includes every inactive index strictly between the two active ones.
- The blending theorem uses the compatible orders of the 2002 article, including the placements of reciprocal type B blocks discussed after (37).
- The trace assertion after (3.17) concerns mixed sectors of the stochastic model. For forward-positive and reverse-nonnegative mixed rates with a common nonzero offset, cyclic traces vanish on words containing the shifted generator and at least one inactive generator. With symmetric inactive rates the unshifted presentation has the indicated scalar character.
- For Appendix B, let every forward rate equal 1, every reverse rate equal 0, and set `x = (0, 1, 0, 0)`. The table satisfies the stochastic rate constraints and has a PBW basis. Every permutation that keeps positive forward rates preserves its order. The obstruction also covers reflections and specializations that let the indicated active coefficients vanish. This compares defining rate tables. The general four-generator criterion checks the classified rates of the four three-generator restrictions.
- The 2002 formulas use nonvanishing of the actual forward coefficient. In (34) this coefficient is `gᵣ − Λₐ` for `r < i` and `gᵣ` for `i < r`.
