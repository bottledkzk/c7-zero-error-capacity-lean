# A lower bound on the Shannon capacity of the seven-cycle

**Θ(C₇) > 3.258838710861247.** An explicit 680-use zero-error code has growth rate **3.25883871086124706444…** per use. The exact value of Θ(C₇) remains open. The Lovász upper bound is approximately 3.317667207394096. [Lovász, 1979](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf)

七环信道中，每个输入符号都可能与左右邻居混淆。这里构造了一组长度为 680 的消息，任意两条至少有一位可以区分。Lean 从七个符号的相邻关系验证到标准图的实数香农容量。[中文论文稿 PDF](output/pdf/c7-zero-error-capacity.pdf) · [论文源文](paper/proof.md) · [Lean 容量定理](C7/Capacity.lean)

| Length | Explicit code | 680th root of its size |
| --- | --- | --- |
| 680 | Leo Tang, 30 October 2026 | 3.25883870544460883237… |
| 680 | This construction | 3.25883871086124706444… |

Tang's pinned code is the strongest entry we located in the open-problem catalogue on 26 November 2026. The rate increment is approximately 5.416638232 × 10⁻⁹. At fixed length the number of messages increases by approximately 1.130254182 × 10⁻⁶ in relative terms. This repository is an AI-assisted research note. Publication here establishes a reproducible comparison with the pinned certificate. [Problem catalogue, entry 9a](https://teorth.github.io/optimizationproblems/constants/9a.html) · [Tang's certificate](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate/tree/b5d6c2c2c981f89f5c62f3db9d26dab045464f81)

## Construction

In the occurrence of the 15-symbol gadget feeding Tang's rightmost branch, change the vertical support from X₁₀ to J₊. Its horizontal support already uses J₊. The two supports have respective sizes 134,689 and 134,753. Relative to the same neutral code, 28,980 and 27,488 words respectively are outside its closed neighborhood. The vertical branch has multiplicity 19. The substitution moves 28,348 words out of the neutral part, adds 29,564 to the horizontal part and increases the auxiliary size by 1,216. The 15-symbol main code still has 49,495,055 words. Three operands of lengths 35, 75 and 60 then feed S3b. A terminal pattern from K4a uses four 170-symbol blocks. The root cardinalities are compared as integers. [Tandon's heterogeneous construction](https://arxiv.org/abs/2608.30273) · [Buys–Polak–Zuiddam](https://arxiv.org/abs/2607.29681) · [Physical construction](construction/build.py)

## Reproduce

Python 3.10+ uses only the standard library. Run in the repository root.

```sh
python construction/build.py --baseline
python construction/build.py
python verify.py
python construction/terminal_exchanges.py
```

The first two commands independently construct the old and new codes from the same five-symbol seed. The third expands the new packet diagram into single-symbol rectangles, rechecks its independence and compares the full proof graph byte-for-byte. The fourth performs a separate finite search over the six nonempty terminal labels. It exhausts all replacements that delete at most four of the 49 terminal patterns and add any number of compatible patterns. It uses exact integer weights.

Lean 4.35.0 and Mathlib v4.35.0 are pinned. With Elan installed the following commands check the real-valued theorem.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Combinatorics.SimpleGraph.Maps Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.CycleGraph Mathlib.Tactic.Linarith
lake build
```

| Lean theorem | Statement |
| --- | --- |
| `C7.Circuit.check_sound` | Each accepted node denotes a code of the stated width and size and satisfies every claimed separation. |
| `C7.Certificate.block_code` | A length-680 code over `Fin 7` has the specified 349-digit cardinality M. |
| `C7.Certificate.repeated_codes` | For every k there is a length-680k code with Mᵏ words. |
| `C7.alpha_680` | M is at most the independence number of the 680th strong power of Mathlib's `cycleGraph 7`. |
| `C7.capacity_gt_decimal` | The real number 3.258838710861247 is strictly below the Shannon capacity of that graph. |

The generic soundness proof is by induction. A single `native_decide` evaluates the 11,217-row certificate and its 280,163 cross-separation claims, so this computational step trusts Lean's native evaluation. The cardinality comparison and the two integer inequalities for the decimal interval use kernel reduction. Python is an independent reproduction path. [Checker](C7/Circuit.lean) · [Certificate theorem and exact integer](C7/Certificate.lean) · [Graph and real-capacity bridge](C7/Capacity.lean)

## Certificate formats and provenance

In `certificate/packets.json` a packet is a base-seven integer with its least significant digit first. Each transition is a mask ID followed by a suffix-state ID. State 0 is the empty language and state 1 accepts the empty word. The 21 roots give seven families for each of the three operands. In `certificate/circuit.txt` each row records width, cardinality, ordered prefix/suffix products and a list of earlier nodes from which all its words are distinguishable. Blank-separated integer fields and product pairs can be read without special-purpose software. [Packet diagram](certificate/packets.json) · [Single-symbol certificate](certificate/circuit.txt)

Polak and Schrijver found the original 367-word code. Itty, Rosin, Carstensen and Reichman, Gao, Buys, Polak and Zuiddam, Tandon and Tang developed or refined the ingredients used here. The seed, eight exchanges, substitution tables and capacity definition are attributed in the notice. The work in this repository consists of the identified support substitution, its physical reconstruction, the rectangular-circuit certification and the stated finite exchange search. [Polak–Schrijver](https://arxiv.org/abs/1808.07438) · [Itty et al.](https://arxiv.org/abs/2607.21517) · [Gao](https://arxiv.org/abs/2607.27869) · [Attribution and licenses](NOTICE)
