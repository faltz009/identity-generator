# Identity Generator

**Walter Henrique Alves da Silva** · ORCID [0009-0001-0857-096X](https://orcid.org/0009-0001-0857-096X) · December 2026

Pure Lean 4.37.1 core · Zero Mathlib · Zero external dependencies · Zero `sorry` · Zero custom axioms · 265 machine-checked theorems.

![The Shape of the Identity Generator — Concentric Hopf Fibration Tower](assets/the-shape.png)

---

## Overview

Start from one operational principle — **to exist is to interact coherently** — ask **what is the minimum needed to recover identity** at each layer of an interaction net while preserving **perpendicularity** and **symmetry** (norm preservation), and prove every step inductively in pure Lean 4.

### 1. One Closed Perpendicular Pair (`S¹`, 2D)
Nothing exists in isolation. Whenever you name a single thing — a number on a line or an object in space — you silently hold an **orthogonal reference** fixed so that thing can be measured against it (`orthogonal_motion_leaves_count_unchanged`). Throughout this repository, an "observer" simply means one fixed reference / compatible measurement frame inside reality (`observer_inside_world`).

Close that perpendicular pair in space and you get the unit circle **`S¹`** (`e^{iθ}`), where arbitrary external scale drops out. Close it in time and you get a directed repeating loop (`R_{t+1} = F(R_t, X_t)`), turning frozen static paradoxes (Liar, Lawvere diagonal walls) into coherent oscillation and frame step-ups — proved with literally **zero axioms** in `RelationalLaws.lean`.

- **Minimal measurement frame:** Fixing any unit reference `e ∈ S¹` and its `90°` quarter-turn `J(e)` decomposes every state orthogonally as `x = ⟨e, x⟩ e + ⟨J e, x⟩ (J e)` with exact length conservation `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²` (`measurement_frame_exact`).
- **Why binary (`S⁰`) isn't enough:** 1D binary signs (`S⁰ = {+1, -1}`) satisfy `(+1)² = (-1)² = +1`, collapsing `(0, 0)` and `(1, 1)` under every encoding and readout so they can **never** compute `AND`, `NAND`, `OR`, or `NOR` without an external gate (`S0_cannot_compute_nand`). Three cyclic states (`C₃`) separate `(0,0)` from `(1,1)` enough for `NAND` with an arbitrary readout, but lack exact opposition `-1` (`C3_has_no_opposition`). Requiring distinction, non-collapsing composition, **and** exact opposition selects **`k = 4`** (`J² = -I, J⁴ = I`) as the **unique minimum admissible order** (`quarter_turn_unique_min_order`, `quarter_turn_order_four_is_least`, where `4, 6, 8, ...` qualify and `4` is least).
- **Universal computation from `J`:** Encoding `0 ↦ 1`, `1 ↦ i`, multiplying `J^a · J^b`, and reading opposition (`Re < 0`) natively implements `AND` / `NAND` (`quarterTurn_implements_nand`), constructively compiling **every finite Boolean function**, **every multi-output map**, and **every Turing machine transition step** (`compileBool_correct`, `compileMulti_correct`, `compileTuringStep_correct`).

### 2. Unfolding the Concentric Tower (`S¹ ⊂ S³ ⊂ S⁷ ⊂ S¹⁵`)
The `S¹` pair only recovers identity for **one distinction** — because it is flat (`ab = ba`), it erases who acted on whom inside an interaction net. Asking what is the minimum needed to recover richer relational information while maintaining perpendicularity and symmetry (via one 3-line inductive doubling rule `CD`, bridged directly from `J` in `cd1_eq_quarterTurn`) unfolds **four concentric Hopf shells**:

- **Core — `S¹` (`2D`, Complex) — One Closed Pair:**  
  A single closed perpendicular relationship (`1 ⊥ i`). Scale-invariant, generates all finite computation, commutative (`ab = ba`).
- **Shell 2 — `S³` (`3 + 1`, Quaternions) — Interacting Pairs (Order):**  
  Pairs of `S¹` pairs (`(a, b)` with `a, b ∈ ℂ`). Three perpendicular spatial axes where **order matters** (`ab ≠ ba`) plus one scalar axis accumulating state (`w`). Largest associative shell where one sequential reference tracks composition unambiguously with zero blind spots.
- **Shell 3 — `S⁷` (`8D`, Octonions) — All Coherent Pairs (Context & Hurwitz Ceiling):**  
  Pairs of `S³` pairs (`(p, q)` with `p, q ∈ ℍ`), wrapping directly around `S³` (`S³ ↪ S⁷ → S⁴`). Now even **grouping / context matters** (`(ab)c ≠ a(bc)`), yet norm preservation still holds (`‖xy‖² = ‖x‖²‖y‖²`). By the sharp Hurwitz dichotomies (`hurwitz_cd_norm_dichotomy`, `hurwitz_cd_no_zero_divisors_dichotomy`), `8D` (`n = 3`) is the **maximum** layer where a single reference holds every coherent pair-relationship and symmetry (`G₂`) intact with zero blind spots.
- **Outer Shell — `S¹⁵` (`16D`, Sedenions) — Complementarity & The Upper Loop:**  
  Pairs of `S⁷` octonions (`A = (u, v)`). Past `8D`, no single reference can recover every state without blind spots (`A · X = 0`) — and that break forces **complementarity** and folds the tower back onto itself.

### 3. Sedenions, Complementarity & the `1/2` Balance Line
At `16D`, a zero divisor (`A · X = 0` with `A ≠ 0, X ≠ 0`) is a **blind spot**: a real state `X` invisible from a single fixed reference `A`. Lean separates this into **three sharp, machine-checked laws**:

1. **`1/2` Balance Determines Reference Orthogonality (`observers_orthogonal_iff_balanced`):**  
   Flipping the second half of `A = (u, v)` gives the partner `A' = (u, -v)` with `⟨A, A'⟩ = ‖u‖² - ‖v‖²`. Thus **`A ⊥ A'` (`90°`) if and only if `‖u‖² = ‖v‖²`** (exact `1/2` balance on the `45° / -45°` diagonals). Across **every** depth `k` of the infinite tower (`16D, 32D, 64D, ...`, assuming `x + x = 0 → x = 0` in `R`), the `2^k` sign-scheduled references are mutually `90°` perpendicular **if and only if every recursive split down to the octonion blocks sits in exact `1/2` balance**.
2. **Purely Imaginary, Perpendicular, `1/2`-Balanced Zero Divisors Determine Blindness (`sedenion_zd_forces_half_equator`, `sedenion_zd_iff_anti_assoc`):**  
   Balance alone does *not* produce a blind spot — a reference anchored by a real scalar component such as `A = (1, e₁)` is `1/2`-balanced with perpendicular halves, yet has **zero** blind spot (`Ā(AX) = 2X`). A genuine `S³` blind spot (`ker(A) ≅ S³`, splitting `16 = 8 + 4 + 4`) occurs precisely when `A = (u, v)` is **purely imaginary (`Re(u) = Re(v) = 0`), perpendicular (`u ⊥ v`), and `1/2`-balanced (`‖u‖² = ‖v‖²`)** (cf. Reggiani, Prop. 2.1, [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Inverting to `-A` keeps the exact same blind spot; turning `90°` to `A' = (u, -v)` sees `ker(A)` at 100% brightness (`sedenion_blind_implies_max_partner`). By `sedenion_complementarity_duality` (`A' · X' = (A · X)'`), complementary reference pairs `(A, A')` and complementary object pairs `(X, X')` (wave/particle, hot/cold, mass/energy, light/dark) are exact duals of the same half-flip.
3. **Complementarity Enables Exact Recovery Even Without Orthogonality (`tower_state_recovery_all`, `decode_readings_exact`, `readings_determine_int_state`):**  
   By the Parallelogram Law (`cd_parallelogram`), `(A, A')` conserves total norm and recovers **every** state with zero loss:
   $$\|A X\|^2 + \|A' X\|^2 = 2\|A\|^2\|X\|^2, \qquad \bar{A}(AX) + \bar{A}'(A'X) = 2\|A\|^2 X.$$
   At every level `k + 3`, the complete `2^k` family recovers `2^k ‖A‖² X`, yielding an exact linear decoder whenever `2^k ‖A‖²` is invertible (and universal injectivity over `ℤ` for every `A ≠ 0`) — **even off the orthogonal locus** (`pathion_nonorthogonal_recovery_witness` exhibits a 32D zero divisor with dot product `-6` that still recovers `40Z` identically).

**The Upper Loop (`16D → G₂ → S³ → S¹`) & `32D+`:**
- Normalized `16D` zero-divisor pairs `(A, X)` correspond directly to **`G₂ = Aut(𝕆)`** (`g2_sedenion_zd_correspondence_int`; over `ℤ` this yields the exact `1,344`-element discrete triple skeleton inside continuous `14D` `G₂`, cf. [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Fixing the perpendicular triple `(u, v, p)` steps straight down **`G₂ ⊃ Stab_u [SU(3)] ⊃ Stab_uv [SU(2) ≅ S³] ⊃ Stab_uvp [{1}]`** (`G2Stab_uv_action`, `G2Stab_uvp_is_identity`), closing the top (`A ⊥ A'`) back onto complementary `S³` worlds and the `1 ⊥ i` pair at `S¹`.
- Above `16D` (`32D, 64D, ...`), nothing qualitatively new breaks (`tower_qualitative_closure`): `2` references fail at `32D` (`pathion_2observer_fails`), `4` (`2²`) restore exact recovery, and `2^k` repeat the exact same complementarity law forever — remaining mutually `90°` perpendicular iff every nested split stays in `1/2` balance.

**Numbers, Primes & the `1/2` Balance Line:**
A number is a **relationship** (like rational ratios `a/b`, or `√2` comparing a square's diagonal to its side). When two equal perpendicular readings meet — `(1, 1)` on the square, `(1 + i)/√2` on the unit circle, or Zeta's paired scale factors `x^s` and `x^{1-s}` — neither side can be privileged: both contribute exact **`1/2`** of the squared norm on the `45°` diagonal (`pythagorean_orthogonal_sum`, `quadratic_scale_invariance_half_law`). On `Re(s) = 1/2`, Zeta's paired scale factors keep equal magnitude so their wave contributions purely rotate without drift; composite numbers factor into smaller independent relationships, while **primes** are the irreducible relational factors that cannot decompose further.

---

## Verify the Proof

```sh
lake build
lake env lean Audit.lean
```

The Lean 4 core is one unbroken linear import chain (`RelationalLaws → QuarterTurn → CayleyDickson → HopfAndSedenions → G2AndProjections`) with zero padding and zero external dependencies:

1. [IdentityGenerator/RelationalLaws.lean](IdentityGenerator/RelationalLaws.lean) — **17 theorems (zero axioms):** Laws 1 & 2, connected web, internal observer, Liar oscillation, Lawvere diagonal wall & frame step-up, memory & non-commutativity.
2. [IdentityGenerator/QuarterTurn.lean](IdentityGenerator/QuarterTurn.lean) — **38 theorems (imports `RelationalLaws`):** Unique minimum admissible order `k = 4` (`1`, `S⁰`, `C₃` fail; `quarter_turn_unique_min_order`), exact orthonormal measurement frame (`measurement_frame_exact`), forced complex multiplication (`brahmagupta_fibonacci`), loop arithmetic tied to Law 2 (`quarterTurn_eq_iterateRef`, `iterLoop_add`, `iterLoop_mul`), and executable compilers for every Boolean function and Turing transition step (`compileBool_correct`, `compileMulti_correct`, `compileTuringStep_correct`).
3. [IdentityGenerator/CayleyDickson.lean](IdentityGenerator/CayleyDickson.lean) — **96 theorems (imports `QuarterTurn`):** Exact bridge `cd1_eq_quarterTurn` (`CD R 1 = Pair R`, `cdMul = complexMul`, `(0,1)·v = J v`), 3-line doubling rule `CD`, universal `cdConj_mul` & `cd_parallelogram`, sharp Hurwitz dichotomies (`↔ n ≤ 3`), Moufang identities (`cd3_moufang_*`), and qualitative closure at `16D` (`tower_qualitative_closure`).
4. [IdentityGenerator/HopfAndSedenions.lean](IdentityGenerator/HopfAndSedenions.lean) — **67 theorems (imports `CayleyDickson`):** Unified Hopf map (`S¹→S¹, S³→S², S⁷→S⁴, S¹⁵→S⁸`), universal `2^k`-observer conservation & decoding (`decode_readings_exact`, `readings_determine_int_state`), 32D non-orthogonal recovery witness (`pathion_nonorthogonal_recovery_witness`), general `1/2`-balance iff orthogonality theorem for all depths `k` (`observers_orthogonal_iff_balanced`), `16 = 8 + 4 + 4` anti-associative kernel, `1/2` zero-divisor equator lock (`sedenion_zd_forces_half_equator`), observer–object complementarity duality (`sedenion_complementarity_duality`), and quadratic `2 ↔ 1/2` orthogonality.
5. [IdentityGenerator/G2AndProjections.lean](IdentityGenerator/G2AndProjections.lean) — **47 theorems (imports `HopfAndSedenions`):** Constructive `G₂ = Aut(𝕆) ↔` `16D` zero-divisor correspondence (`g2_sedenion_zd_correspondence_int`), stabilizer chain `G₂ ⊃ SU(3) ⊃ SU(2) ≅ S³ ⊃ {1}` (`G2Stab_uv_action`, `G2Stab_uvp_is_identity`), and projections out of the tower: bits `S⁰`, scalar arithmetic `R ↪ CD R n`, `Cl(0,2)` & `Spin(3) → SO(3)`, isometric Euclidean embedding `R^m ↪ CD R m` (`embedRm_linear_injective_isometric`), and universal finite group orthogonal embedding `G ↪ O(|G|)` (`cayley_orthogonal_embedding`).
- [IdentityGenerator.lean](IdentityGenerator.lean) & [Audit.lean](Audit.lean) — root library and axiom audit of **83 headline theorems** across all 5 layers (**265 total theorems**, **4,070 lines**, zero `sorry`, zero custom axioms).
