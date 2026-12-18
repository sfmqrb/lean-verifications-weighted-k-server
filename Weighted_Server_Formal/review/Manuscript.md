# Checking the revised manuscript against Lean

The 15-page paper uses three pairwise unit-distant points in the opening example. The light starts at a and the heavy at c. The proofs of the three main results are unchanged. The statement of Proposition 4.2 spells out that the four points may vary with the weight.

## Assumptions checked in the source review

| Topic | Check |
| --- | --- |
| Input and service | Requests form a finite list. At each prefix a server must occupy the newest requested point. The policy can use the given metric, weights and start. It receives no later request or final sequence length. |
| Distance and starting positions | Each move costs the sum of the weighted distances of all the servers. Ordinary online and offline routes start at the same configuration. The comparison includes zero-cost optima. Only work functions charge an additional terminal move. |
| Metrics | The space may be infinite. The model assumes nonemptiness for free starts. A prescribed start already supplies points. The main results impose no compactness, completeness or diameter bound. |
| Theorems 1.1 and 1.2 | The three-server ratio is universal. The one-heavy ratio is uniform in W, and the spread version allows the additional factor ψ. The exceptional server can be distinguished even in a tie. |
| Theorem 1.3 | Both constants must be uniform on the fixed family. The reduction turns a policy satisfying (1.1) into a competitive one. Existence of such an input policy for all weights and all k is an open question. |
| Section 2 | Equality is on the dependent side. The potential gain is measured over an entire phase ending in a refusal. Doubling uses attained ordinary optima on admissible segments. |
| Section 3 | The lightest weight is positive and minimal, including when equal weights occur. Relabelling acts freely on assignment permutations. Relocating light servers to future first requests constructs an offline comparison route only. |
| Section 4 | The number of misses is bounded separately at each request. The upper bound needs strictly fewer than one eighth. The lower bound at equality varies both V and the four-point subset of the line. It rules out a constant uniform over both. |
| Sections 5 and 6 | The reset reveals no leaf price. The projected policies start at the projected initial states. The ordering of candidates agrees with the formal choices. A gap may be partial, and the bit timing comparison includes a final gap with no reset. |

## Scope

The Lean README maps each result to its formal declarations and describes the remaining differences in presentation. The source reviews checked the correspondence of the English claims with those declarations. The build, dependency audit and replay logs record the automated checks of the formal development. Lean does not judge natural-language correspondence, historical claims, authorship or open-problem status.
