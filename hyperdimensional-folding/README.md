# The Noise & Hyperdimensional Folding Theorem

**One continuous preservation law running up the entire tower (`S¹ → S³ → S⁷ → S¹⁵ → 2ⁿ`): why discrete identity survives across a million steps in time and arbitrarily many dimensions in space without losing a single bit.**

![Noiseless dimensional folding: difference (90 degrees) and sameness (symmetry) closing into Euler's minimal loop, stacking through 2D, 4D, 8D, and 16D under one shared scalar 1, recovering 100% across 16D zero divisors with two complementary views, folding both views into a single pole, unfolding back out without loss, and repeating recursively at 32D and any 2^n dimension](folding-demo.webp)

*Interactive responsive canvas (`16:9` desktop & `9:16` mobile portrait, scrub bar & chapter jumps): [folding-demo.html](folding-demo.html) (`Space` to pause, `← / →` to step, `?ratio=9:16` for vertical preview, `?t=seconds` to freeze any frame).*

**Relation to the Geometrical Theory of Communication & Shannon (1948):** Shannon's theory has two pillars — defining the **bit** (source coding) and sending discrete messages across a **noisy channel** without losing information (channel coding). Closing Shannon's bit into Euler's loop (`S¹`) supplies the geometric alphabet; the unified theorem below supplies the **geometric noisy-channel layer** across every rung of the tower — exact perturbation preservation and linear state recovery in `S¹`, `S³`, `S⁷`, and across arbitrarily high `2^{k+3}` dimensions via `2ᵏ` Hadamard sign-flipped channels, cleanly separating single-view blindness, decoder collapse, and true rank loss.

All algebraic theorems below are machine-checked in pure Lean 4 ([../IdentityGenerator/HopfAndSedenions.lean](../IdentityGenerator/HopfAndSedenions.lean), zero Mathlib, zero `sorry`, zero custom axioms) and independently tested across `S³`, `S⁷`, `16D`, `32D`, and `64D` in [verify_folding.py](verify_folding.py).

---

## 1. One Theorem Across the Entire Tower (Why Noise Preservation = Folding)

**The Noise Theorem and Hyperdimensional Folding are not two separate theorems — they are one single identity-preservation law across every level `n = 1, 2, 3, 4, 5, ...` of the Cayley–Dickson tower.**

Every discrete identity rests on **difference** (`90°` perpendicularity, so moving one quantity does not blend into another) and **sameness** (symmetry, returning whole to the same reference). Closed together, they form **Euler's loop (`S¹`)**. Each doubling pairs two complete copies of the previous whole under **one shared multiplicative identity (`1`)**, turning the second half's scalar reference `90°` into the new perpendicular direction separating them:

| Rung | Structure (`+1` shared scalar) | Views Needed | Exact Noise Propagation & Recovery | What Becomes Detectable |
|---|---|---|---|---|
| **`S¹` (`2D`)** | `1` dir `+ 1` scalar | **`1`** (`k = 0`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` (`noise_exact_propagation_s1`) | State edits; swaps invisible (`ab = ba`) |
| **`S³` (`4D`)** | `3` dirs `+ 1` scalar | **`1`** (`k = 0`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²`, `P̄(Pg) = g` (`noise_exact_propagation_s3`) | **+ Order swaps** (`Re = 0`) vs. insertions/deletions (`T = ±D`) |
| **`S⁷` (`8D`)** | `7` dirs `+ 1` scalar *(Hurwitz ceiling)* | **`1`** (`k = 0`) | **Both** `(Lg)R` and `L(gR)` preserve `‖g - g'‖²`, `P̄(Pg) = (gP)P̄ = g` (`noise_exact_propagation_s7`) | **+ Context / grouping** changes (`(Lg)R ≠ L(gR)`) |
| **`S¹⁵` (`16D`)** | `15` dirs `+ 1` scalar *(zero divisors)* | **`2`** (`k = 1`) | Single view blinds `4/16` (`A·B = 0`); `2` views recover `100%` (`noise_chain_propagation_all`) | **+ Complementarity** (`16 = 8 ⊕ 4 ⊕ 4` erasure code) |
| **`2^{k+3}D` (`32D, 64D, …`)** | `(2^{k+3}-1)` dirs `+ 1` scalar | **`2ᵏ`** *(sharp worst-case min)* | `∑ ‖O_s(A)Δ‖² = 2ᵏ‖A‖²‖Δ‖²`, two-sided chains `= (2ᵏ)²‖L‖²‖R‖²‖Δ‖²`, Any-Block fold-back to `8D` | **Recursive noiseless folding**: any preserved `2ⁿ` identity folds into `1` pole and unfolds untouched |

**Why Noise Theorem = Folding:**
- **Below the Hurwitz ceiling (`S¹`, `S³`, `S⁷`, `k = 0`, `2⁰ = 1` view):** Norm composition holds (`‖xy‖² = ‖x‖²‖y‖²`), so **one view** propagates every perturbation `Δ = g - g'` with exact unchanged length and recovers states with a single conjugate (`P̄(Pg) = g`).
- **Past the Hurwitz ceiling (`16D, 32D, 64D, ...`, `n = k + 3`):** Single-view perfection ends and **zero divisors** appear — for the first time, two nonzero numbers can multiply and give zero (`A · B = 0`, blinding `4/16 = 25%` of `16D` and up to `2ⁿ - 4n + 4` of `2ⁿD`). **Folding across the `2ᵏ` Hadamard sign-flipped views IS literally how the Noise Theorem continues past `8D`:**
  - **The sedenion is the new bit.** Every doubling above `8D` adds one sign flip (`(u, v) ↦ (u, -v)`), giving `2ᵏ` views of the *same* reference `A`.
  - **No perturbation can hide** in any single-view or two-sided chain (`hyperdim_noise_propagation_all`, `noise_chain_propagation_all` — reducing at `k = 0` directly to `S⁷`!).
  - **Exact linear fold-back (`Any-Block Decoder`)** combines the `2ᵏ` views with Walsh–Hadamard weights to cancel every other slice and fold all `2^{k+3}` dimensions straight back onto **any** single `8D` octonionic block (where no zero divisors exist) — recovering `100%` of `X` even where the naive global decoder collapses to zero.
  - **Sharp worst-case optimality (`worst_case_every_sign_necessary`):** At every depth `k`, there exists a single nonzero reference `A` where omitting even **one** of the `2ᵏ` sign-flipped views makes some nonzero state completely invisible.
  - **Recursive closure:** Read **inward**, as long as the required distinctions are preserved at any rung (`1` view up to `8D`, `2` at `16D`, `4` at `32D`, `2ᵏ` at `2^{k+3}D`), an entire `2ⁿ` identity folds cleanly into **a single pole (`1`)** of a fresh minimal loop — free to pair at `90°` (`i`) with any other identity — and unfolds right back out without loss.

---

## 2. The Unfolding Rule (Why Two Discrete References Force the Whole Tower)

Classical Hurwitz–Albert uniqueness stopped at `8D` because it required global length preservation (`‖xy‖ = ‖x‖‖y‖`), which breaks at `16D`.

In [CayleyDickson.lean](../IdentityGenerator/CayleyDickson.lean), `two_reference_doubling_unique` and `cd_two_reference_consistent_all` prove a strictly stronger operational rule:
- Fix only **two** discrete references: the unit `1` and the newly adjoined perpendicular direction `ℓ` (`‖ℓ‖² = 1`, `ℓ ⊥ B`).
- Require only that states indistinguishable relative to `f ∈ {1, ℓ}` remain indistinguishable when both states and `f` undergo a common left or right interaction (`x ⊥ f ⇒ xz ⊥ fz ∧ zx ⊥ zf`).
- That single requirement **uniquely forces the exact Cayley–Dickson multiplication rule** `(a + bℓ)(c + dℓ) = (ac - d̄b) + (da + bc̄)ℓ`, **and stays `100%` consistent at `16D, 32D, 64D, ...` to infinity**.

---

## 3. Single-View Noise Preservation (`S¹ → S³ → S⁷`, `k = 0`, Hurwitz Ceiling)

Up to `8D` (`n = 1, 2, 3`), a single unit-norm sequence preserves every edit's exact Euclidean size with zero decay and zero blow-up (machine-checked in [HopfAndSedenions.lean](../IdentityGenerator/HopfAndSedenions.lean)):

| Theorem | Level | Exact Statement | Operational Meaning |
|---|---|---|---|
| `noise_exact_propagation_s1` | `S¹` (`2D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` | Exact noise propagation on the minimal loop (`ab = ba` hides order swaps). |
| `noise_exact_propagation_s3` | `S³` (`4D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` | Exact propagation across sequences of arbitrary length (verified over `1,000,000` steps in `verify_folding.py`). |
| `noise_single_step_recovery_s3` | `S³` (`4D`) | `P̄ · (P · g) = g` | Adjacent stored prefixes recover every individual step (`O(log n)` binary search locates a single edit; `m` checkpoints narrow it to `⌈n/m⌉`). |
| `noise_swap_preserves_re_s3` | `S³` (`4D`) | `Re(ab) = Re(ba)` | Reordering two steps leaves the real trace untouched (`Re(ab - ba) = 0`). |
| `noise_unit_edit_trace_s3` | `S³` (`4D`) | `‖g - 1‖² = 2(1 - Re g)` | Insertions/deletions shift the real trace proportionally (`T = ±D`), cleanly separating **missing/added** (`T ≠ 0`) from **reordered** (`T = 0`) edits. |
| `noise_exact_propagation_s7` | `S⁷` (`8D`) | `‖(Lg)R - (Lg')R‖² = ‖g - g'‖²` **and** `‖L(gR) - L(g'R)‖² = ‖g - g'‖²` | Even without associativity, **both** groupings preserve exact noise magnitude in one view — while changing grouping (`(Lg)R ≠ L(gR)`) itself becomes detectable. |
| `noise_single_step_recovery_s7` | `S⁷` (`8D`) | `P̄ · (P · g) = g` **and** `(g · P) · P̄ = g` | Octonion alternativity retains exact two-sided step inversion right up to the `8D` Hurwitz ceiling. |

*(Scope boundary: at `S³`, a single final product preserves exact magnitude for one substitution, while distinct histories can share the same endpoint — e.g. commuting swaps or `ij = k = (-i)(-j)` — which is why locating *where* an edit happened requires stored checkpoints/prefixes.)*

---

## 4. Folded Noise Preservation Past `8D` (`S¹⁵ → 2^{k+3}D`, All `k : Nat`)

Past `8D`, move into any power-of-two space `CD R (k + 3)` of dimension `2^{k+3}` (`8D, 16D, 32D, 64D, ...`). Given **any** nonzero reference `A` (even a top-dimensional zero divisor blinding `2ⁿ - 4n + 4` dimensions), generate its `2ᵏ` sign-flipped family `{O_s(A)}` (`s ∈ ObsSign k`, one sign bit per doubling above `8D`). Setting `k = 0` recovers `S⁷` (`1` view) as the exact base case.

### 4.1 Exact Single-Step & Two-Sided Chain Noise Propagation Across All Dimensions
Machine-checked in `hyperdim_noise_propagation_all` and `noise_chain_propagation_all`:

$$\sum_{s \in \text{ObsSign } k} \|O_s(A) \cdot X - O_s(A) \cdot X'\|^2 \;=\; 2^k \|A\|^2 \, \|X - X'\|^2,$$

$$\sum_{s_1, s_2} \|(O_{s_1}(L) g) O_{s_2}(R) - (O_{s_1}(L) g') O_{s_2}(R)\|^2 \;=\; \sum_{s_1, s_2} \|O_{s_1}(L) (g O_{s_2}(R)) - O_{s_1}(L) (g' O_{s_2}(R))\|^2 \;=\; (2^k)^2 \|L\|^2 \|R\|^2 \|g - g'\|^2.$$

- Every perturbation `Δ = X - X'` or `g - g'` in `2^{k+3}`-dimensional space propagates with **exact** total squared length — **both** for single interactions and for two-sided chains under **both** parenthesizations, even when `L` and `R` are maximally blind zero divisors (`68.75%` blind in `64D`!).
- **Channel orthogonality ⟺ `1/2` balance (`observers_orthogonal_iff_balanced`):** The `2ᵏ` sign-flipped views are mutually `90°` perpendicular if and only if every recursive split down to the `8D` blocks sits in exact `1/2` balance.
- **Sharp reversal back to Hurwitz (`two_observer_recovery_iff_hurwitz`):** Just `2` complementary sign-flipped views recover every state at level `n + 1` **if and only if `n ≤ 3`** (`16D` is the unique level where one sign flip `(A, A')` suffices).

### 4.2 The Exact Cost of Recoverability
- **Sufficiency (`readings_determine_int_state`):** For every nonzero integer reference `A`, all `2ᵏ` sign-flipped readings together uniquely distinguish every integer state `X`.
- **Single-sided sharp worst-case necessity (`worst_case_every_sign_necessary`):** At every depth `k`, there exists a single nonzero integer reference `A` where each of the `2ᵏ` views uniquely sees a state invisible to all other `2ᵏ - 1` views — omitting even one view loses information.
- **Two-sided necessity in 16D (`every_sign_pair_necessary_16d`):** A schedule fixed before choosing the references needs all four sign pairs. Omit any pair and we can choose `L, R` so that only the omitted pair detects a nonzero change, under either grouping.

### 4.3 The Any-Block Octonionic Fold-Back Decoder
Write `A` as `2ᵏ` octonionic blocks `(a_j)` indexed by `j ∈ ObsSign k`, with `E_j(a_j)` placing `a_j` in slot `j` (zero elsewhere) and Walsh–Hadamard weights `χ_s(j) ∈ {+1, -1}`. Three machine-checked theorems fold the `2ᵏ` readings straight back onto **any** single `8D` block:

1. **Hadamard Collapse (`hadamard_fold_observer_to_block`, `any_block_hadamard_collapse`):**
   $$\sum_{s} \chi_s(j)\, \big(O_s(A) \cdot X\big) \;=\; 2^k \big(E_j(a_j) \cdot X\big).$$
   Combining the `2ᵏ` readings with the `j`-th Hadamard sign pattern cancels every other block identically.
2. **Single-Block Alternativity Across All Dimensions (`embedBlock_alternativity_cancel`):**
   Even though `CD R (k + 3)` is **not** alternative for `k ≥ 1`, every single-block element `E_j(a)` obeys all four exact cancellation laws on every state `X ∈ CD R (k + 3)`:
   $$\overline{E_j(a)}\,(E_j(a)\, X) = \|a\|^2 X, \qquad (X\, E_j(a))\,\overline{E_j(a)} = \|a\|^2 X$$
   (proved by induction on `k` using *only* octonion alternativity at `k = 0`).
3. **Exact Linear Reconstruction (`any_block_folding_decoder`, `decode_any_block_exact`):**
   $$\overline{E_j(a_j)} \left(\sum_{s} \chi_s(j)\, Y_s\right) \;=\; \big(2^k \|a_j\|^2\big)\, X.$$
   Whenever `2ᵏ ‖a_j‖²` is invertible for **any** single octonion block `j`, the entire `2^{k+3}`-dimensional state `X` is recovered with `100%` exactness!

### 4.4 Losing Information vs. Using the Wrong Decoder (`pathion_mod5_decoder_separation`)
In `32D` (`CD Int 5`), take the unbalanced zero divisor `A = (sedWitnessA, 2 · sedWitnessA)` (`‖A‖² = 10`):
- **Global conjugate-back decoder (`tower_state_recovery_all`):** returns `4 · 10 · Z = 40 Z`, which **vanishes identically `mod 5`** (`40 ≡ 0 mod 5`).
- **Any-Block Folding Decoder (`pathion_mod5_decoder_separation`):** returns **`4 Z`** on block `0` and **`16 Z`** on block `2` — both invertible `mod 5` (`4 ≡ -1`, `16 ≡ 1 mod 5`), recovering `100%` of `Z mod 5`!
- **True observability loss (`mod 2`):** all four sign-flipped observers coincide modulo `2` (joint rank collapses from `32` to `16`), where no decoder can recover the lost half.

This machine-checks the sharp three-way separation:
1. **Single-view blindness** (`A · X = 0` — solved by sign-flipping to complementary views),
2. **Decoder failure** (`40 Z ≡ 0 mod 5` — information is still `100%` intact in the raw readings; switching to the octonionic fold-back decoder recovers all `32` dimensions),
3. **True observability collapse** (`mod 2` — sign flips collapse onto each other, permanently losing half the space).

### 4.5 Spatial vs. Temporal Folding
- **Spatial folding (Erasure-Resilient Channel Code):** At `16D`, a canonical zero-divisor pair `(A, A')` splits `16 = 8 ⊕ 4 ⊕ 4` (`rank 12` each, `8D` shared octonionic core). Losing an entire view still leaves `75%` (`12/16`) instead of `50%` (`8/16`).
- **Temporal folding (Space Through Time):** A single local apparatus cycling through the `2ᵏ` Hadamard sign flips over time folds an arbitrarily high-dimensional `2^{k+3}` state without losing norm or information (for a stationary or dynamically compensated state).

---

## 5. The Universal Sedenion Folding Phase Transition (`β_c = 2` at All `n ≥ 4`)

Why does `16D` behave like a true phase transition — and what happens as dimension keeps climbing (`32D, 64D, ...`)?

- **Below `8D` (`n ≤ 3`):** Every unit reference acts isometrically (`L_A^T L_A = I`). There is zero folding, zero dispersion, and no phase transition.
- **At `16D` (`n = 4`) and every higher doubling (`n ≥ 4`):**
  1. Decomposing any reference `A = r · 1 + s · ℓ + w` (`w ⊥ 1, ℓ`) separates the two fixed references into a flat floor: `L_A^T L_A = (r² + s²) I - L_w²`, and every eigenspace (including the blind kernel) stays quantized in irreducible `4D` (`S³`) quaternionic blocks (Biss–Christensen–Dugger–Isaksen 2009, Lemma 3.5 & §3).
  2. Anti-commutation `L_w L_ℓ + L_ℓ L_w = 0` forces `L_w` on the `+i`-eigenspace of `L_ℓ` to be a complex skew-symmetric matrix `M(w)` whose Pfaffian factors out the universal `4D` isometric core `span{1, ℓ, w, wℓ}`:
     $$\det(L_w^T L_w) = \|w\|^{16}\, |Q_n(w)|^8, \qquad \deg Q_n = 2^{n-2} - 2.$$
     At `8D`, `deg Q_3 = 0` (`Q_3 ≡ 1`, rigid). At `16D`, `deg Q_4 = 2`, and `Q_4(w) = ⟨w, w'⟩ + i ⟨w, L_ℓ w'⟩` — **literally the complex inner product of the observer `w` with its complementary partner `w'`**, vanishing iff `w` sits in exact `1/2` balance and `90°` perpendicularity with `w'`.
  3. At every generic `4D`-kernel zero divisor (`16D, 32D, 64D, ...`), the transverse perturbation space inside `span{1, ℓ}⊥` is strictly `2`-dimensional (`{B ∈ so(4) : B L_ℓ + L_ℓ B = 0}`), giving **exact universal codimension `2 + 2 = 4`** (`dim Z_4(CD_n) = 2ⁿ - 5`: `11` in `S¹⁵`, `27` in `S³¹`, `59` in `S⁶³`).
  4. Therefore, under the weakest-response horizon action `S_min(A) = log λ_min(L_A^T L_A)`, the condensation threshold onto the blind horizon stays locked at **`β_c = codim / 2 = 4 / 2 = 2`** (with Fisher divergence `g_{ββ} ~ (2 - β)⁻²`) at **every** dimension `16D, 32D, 64D, ...` — even while a typical single perspective plunges exponentially toward blindness (`E[λ_min]` drops `1.000 → 0.250 → 0.079 → 0.033` across `8D → 16D → 32D → 64D`).

---

## 6. Prior Art vs. New Contributions (Honest Boundary)

| Result | Status / Attribution |
|---|---|
| `L_A^T L_A = (r² + s²) I - L_w²`, `4`-multiplicity of eigenspaces/kernels, `16D` spectrum `1, 1 ± δ`, and max annihilator `2ⁿ - 4n + 4` | **Known prior art:** Moreno (1998); Biss, Christensen, Dugger & Isaksen (2009, `arXiv:0905.2987`). |
| **Two-reference doubling uniqueness past `8D`** (`two_reference_doubling_unique`, `cd_two_reference_consistent_all`) | **New — machine-checked in Lean 4** (`CayleyDickson.lean`). |
| **Unified Tower-Wide Noise & Folding Theorem (`S¹ → S³ → S⁷ → 2^{k+3}D`)**: single-view exact propagation (`noise_exact_propagation_s1/s3/s7`, `noise_single_step_recovery_s3/s7`, `noise_swap_preserves_re_s3`, `noise_unit_edit_trace_s3`) and `2ᵏ`-view folded single-step & two-sided chain propagation (`hyperdim_noise_propagation_all`, `noise_chain_propagation_all`) | **New — machine-checked in Lean 4** (`HopfAndSedenions.lean`). |
| **`1/2`-Balance ⟺ Orthogonality, `2`-Observer `⟺ n ≤ 3`, & Sharp Worst-Case View Bounds** (`observers_orthogonal_iff_balanced`, `two_observer_recovery_iff_hurwitz`, `worst_case_every_sign_necessary`, `every_sign_pair_necessary_16d`) | **New — machine-checked in Lean 4** (`HopfAndSedenions.lean`). |
| **Any-Block Octonionic Fold-Back Decoder & `32D mod 5` Decoder Separation** (`any_block_folding_decoder`, `decode_any_block_exact`, `pathion_mod5_decoder_separation`) | **New — machine-checked in Lean 4** (`HopfAndSedenions.lean`). |
| **Complex Pfaffian partner identity `Q_4(w) = ⟨w, w'⟩ + i ⟨w, L_ℓ w'⟩` & universal codimension-`4` / `β_c = 2` horizon condensation across `16D, 32D, 64D`** | **New — derived & numerically verified** (`verify_folding.py` & `../important-theorems/scripts/phase_transition_probe.py`). |

---

## Run the Verification

```sh
# 1. Machine-check all algebraic theorems in Lean 4 (zero Mathlib, zero sorry, zero custom axioms)
cd .. && lake build && lake env lean Audit.lean

# 2. Run the standalone numerical verification (S³ 1M-step, S⁷ both groupings,
#    16D/32D/64D top-blind single-step & two-sided chain folding, 32D mod-5 separation,
#    and universal codimension-4 horizon check)
python3 verify_folding.py
```
