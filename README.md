# Identity Generator

**Walter Henrique Alves da Silva** · ORCID [0009-0001-0857-096X](https://orcid.org/0009-0001-0857-096X) · December 2026

Pure Lean 4.37.1 core · Zero Mathlib · Zero external dependencies · Zero `sorry` · Zero custom axioms · 265 machine-checked theorems.

![The Shape of the Identity Generator — Concentric Hopf Fibration Tower](assets/the-shape.png)

---

## Overview

This repository tests one claim from first principles in pure Lean 4:

1. **One minimal generator taken from a measurement (`S¹`):** Nothing exists in isolation — naming a thing always implies an orthogonal fixed reference. Closing that perpendicular pair (`1 ⊥ i`, the `90°` quarter-turn `J` with `J² = -I, J⁴ = I`) gives the smallest closed generator with exact opposition and universal computation.
2. **Forced geometry up the tower (`S¹ ⊂ S³ ⊂ S⁷ ⊂ S¹⁵`):** Asking what is needed to recover identity as interactions gain order (`3 + 1`, `S³`) and context (`8D`, `S⁷` — the Hurwitz single-reference ceiling) forces the concentric Hopf tower, hitting single-reference blind spots at `16D` (`S¹⁵`) that resolve into **complementarity** (`A ⊥ A'` on the `1/2` balance line) and fold back through `G₂`.
3. **Every finite object and computable process from the same generator:** Out of that single unbroken 5-layer chain project executable Boolean & Turing-step compilers, scalar arithmetic, `Cl(0, 2)`, `Spin(3) → SO(3)`, every finite-dimensional Euclidean space `R^m`, and every finite group `G ↪ O(|G|)` — verified across **265 theorems** with zero Mathlib, zero `sorry`, and zero custom axioms.

---

## The Five Layers

The proof unfolds strictly linearly — one module per logical move, each importing the previous one — driven throughout by a single question: **what is the minimum needed to recover identity at this layer of an interaction net while keeping perpendicularity and symmetry alive?**

### 1. Before Geometry — The Relational Laws (`RelationalLaws.lean`)
Before numbers or space enter, two mirrored operational laws govern identity (**17 theorems, literally zero axioms**). First, **existence is interaction**: anything unreachable from a reference by a finite chain of interactions is strictly unobservable, closing reality into a single connected web with every observer inside it (`disconnected_is_unobservable`, `connected_world_single_web`, `observer_inside_world`). Throughout this repo, an "observer" is never a mystical agent outside the world — it is simply the **orthogonal fixed reference / compatible measurement setup** silently implied whenever you highlight any single thing.

Second, **coherence requires directionality**: frozen self-reference jams immediately on the Liar paradox (`static_liar_impossible_prop`) and Lawvere's diagonal wall (`no_complete_static_encoding`). Introducing a directed step turns paradox into a repeating loop (`R_{t+1} = F(R_t, X_t)`), stepping up a frame breaks the static wall (`step_up_breaks_wall`), retaining memory requires state (`memoryless_forgets_history`), and recording who acted on whom requires breaking commutativity (`commutative_erases_order`).

### 2. The Minimal Measurement Generator (`QuarterTurn.lean`)
Insert those relational laws into geometry: fix a reference (`1`), open one independent perpendicular direction (`i`), and close the pair so arbitrary external scale disappears (`S¹`). Moving along one axis leaves the reading on the other unchanged (`orthogonal_motion_leaves_count_unchanged`), and for any unit reference `e ∈ S¹`, `(e, J e)` forms an exact orthonormal measurement frame decomposing every state as `x = ⟨e, x⟩ e + ⟨J e, x⟩ (J e)` with exact Parseval conservation `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²` (`measurement_frame_exact`).

Why isn't binary (`{0, 1}`) the floor? Multi-bit binary (`1101 = 1·2³ + 1·2² + 0·2¹ + 1·2⁰`) secretly borrows both perpendicularity (independent bit slots) and the exponential map (`2^k`) while throwing away rotation. On its own, 1D binary (`S⁰ = {+1, -1}`) satisfies `(+1)² = (-1)² = +1`, collapsing `(0, 0)` and `(1, 1)` under every encoding and readout so it can **never** compute `AND`, `NAND`, `OR`, or `NOR` without bolting on an external gate (`S0_cannot_compute_nand`). Three cyclic states (`C₃`) separate `(0,0)` from `(1,1)` enough for `NAND` with an arbitrary readout, but lack exact opposition `-1` (`C3_has_no_opposition`). Requiring distinction, non-collapsing composition, **and** exact opposition forces **`k = 4`** (`J² = -I, J⁴ = I`) as the **unique minimum admissible order** (`quarter_turn_unique_min_order`, `quarter_turn_order_four_is_least`, where `4, 6, 8, ...` qualify and `4` is least).

Requiring unit `(1, 0)` and `J² = -I` uniquely forces complex multiplication (`quarter_turn_forces_complex_mul`, `brahmagupta_fibonacci`), links loop iteration directly to Law 2 (`quarterTurn_eq_iterateRef`, `iterLoop_add`, `iterLoop_mul`), and turns opposition readout (`Re(J^a · J^b) < 0`) natively into `AND` / `NAND` — yielding directly executable compilers (`compileBool`, `compileMulti`, `compileTuringStep`) for **every** finite Boolean function, multi-output map, and Turing machine transition step.

### 3. Unfolding the Tower — Order, Context & the Hurwitz Ceiling (`CayleyDickson.lean`)
The `S¹` pair only recovers identity for **one isolated distinction** — because it is commutative (`ab = ba`), it erases interaction order inside a net. Asking what is the minimum needed to recover richer relational structure while preserving perpendicularity and symmetry (norm preservation) unfolds one 3-line doubling rule `CD` bridged directly from `J` (`cd1_eq_quarterTurn`):

- **`S³` (`3 + 1`, Quaternions) — Interacting Pairs:** Pairs of `S¹` pairs (`(a, b)` with `a, b ∈ ℂ`). Three perpendicular axes where **order matters** (`ab ≠ ba`) plus one scalar axis accumulating state (`w`). This is the largest associative shell where a single sequential reference tracks composition unambiguously with zero blind spots.
- **`S⁷` (`8D`, Octonions) — All Coherent Pairs (Hurwitz Ceiling):** Pairs of `S³` pairs (`(p, q)` with `p, q ∈ ℍ`), wrapping directly around `S³` (`S³ ↪ S⁷ → S⁴`). Now even **grouping / context matters** (`(ab)c ≠ a(bc)`), yet length preservation (`‖xy‖² = ‖x‖²‖y‖²`) still holds with zero blind spots and `8D` carries the Moufang identities (`cd3_moufang_middle/left/right`).

By the sharp Hurwitz dichotomies (`hurwitz_cd_norm_dichotomy`, `hurwitz_cd_no_zero_divisors_dichotomy`), `8D` (`n = 3`) is the hard single-reference ceiling: every coherent pair-relationship and unbroken symmetry fits here, and past `8D` no single fixed reference can preserve lengths anymore. By `16D` (`n = 4`), every qualitative algebraic loss has already occurred (`tower_qualitative_closure`).

### 4. Past One Reference — Sedenions, Complementarity & the `1/2` Balance Line (`HopfAndSedenions.lean`)
At `16D` (`S¹⁵`, Sedenions), a single reference `A = (u, v)` finally hits **zero divisors (`A · X = 0` with `A ≠ 0, X ≠ 0`)** — a real state `X` completely invisible from reference `A`. Rather than a broken algebra, `16D` is the **highest frame from which complementary pairs themselves are observed** (wave and particle, hot and cold, mass and energy, light and dark): any single `3 + 1` slice shows one bright face while hiding its twin, and recovering the real object requires pairing complementary perspectives.

Lean sharpens `16D` and all higher depths `2^{k+3}` into **three distinct, machine-checked laws**:

1. **`1/2` Balance Determines `90°` Reference Orthogonality (`observers_orthogonal_iff_balanced`):** Flipping the second half of `A = (u, v)` gives the partner `A' = (u, -v)` with `⟨A, A'⟩ = ‖u‖² - ‖v‖²`, so `A ⊥ A'` iff `‖u‖² = ‖v‖²`. Across **every** depth `k` of the infinite tower (`16D, 32D, 64D, ...`, assuming `x + x = 0 → x = 0` in `R`), the `2^k` sign-scheduled references are mutually `90°` perpendicular **if and only if every recursive split down to the octonion blocks sits in exact `1/2` balance**.
2. **Purely Imaginary, Perpendicular, `1/2`-Balanced Zero Divisors Determine `S³` Blindness (`sedenion_zd_forces_half_equator`, `sedenion_zd_iff_anti_assoc`):** Balance alone does *not* make a reference blind — a reference anchored by a real scalar component such as `A = (1, e₁)` is `1/2`-balanced with perpendicular halves yet has zero blind spot (`Ā(AX) = 2X`). A genuine `S³` blind spot (`ker(A) ≅ S³`, splitting `16 = 8 + 4 + 4`) occurs precisely when `A = (u, v)` is purely imaginary (`Re(u) = Re(v) = 0`), perpendicular (`u ⊥ v`), and `1/2`-balanced (`‖u‖² = ‖v‖²`) (Reggiani, Prop. 2.1, [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Flipping `180°` to `-A` keeps the exact same blind spot; turning `90°` to `A'` sees `ker(A)` at 100% brightness (`sedenion_blind_implies_max_partner`). By `sedenion_complementarity_duality` (`A' · X' = (A · X)'`), complementary reference pairs `(A, A')` and complementary object pairs `(X, X')` are exact duals of the same half-flip.
3. **Complementarity Recovers Every State Even Without Orthogonality (`tower_state_recovery_all`, `decode_readings_exact`, `readings_determine_int_state`):** By the Parallelogram Law (`cd_parallelogram`), `‖AX‖² + ‖A'X‖² = 2‖A‖²‖X‖²` and `Ā(AX) + Ā'(A'X) = 2‖A‖² X`. Above `16D` (`32D, 64D, ...`), nothing qualitatively new breaks: `2` references fail at `32D` (`pathion_2observer_fails`), while the complete `2^k` family always recovers `2^k ‖A‖² X` (an exact linear decoder whenever `2^k ‖A‖²` is invertible, and universal injectivity over `ℤ` for every `A ≠ 0`) — **even when the references are not perpendicular** (`pathion_nonorthogonal_recovery_witness` exhibits a 32D zero divisor with dot product `-6` that still recovers `40Z` identically).

**Numbers, Primes & the `1/2` Balance Line:** A number is a relationship (a ratio against a fixed perpendicular reference, like `a/b` or `√2` on the square's diagonal). Whenever two equal perpendicular readings meet — `(1, 1)` on the square, `(1 + i)/√2` on the unit circle, or Zeta's paired scale factors `x^s` and `x^{1-s}` — neither side can be privileged: both carry exact `1/2` of the squared norm on the `45°` diagonal (`pythagorean_orthogonal_sum`, `quadratic_scale_invariance_half_law`). On `Re(s) = 1/2`, Zeta's paired scale factors keep equal magnitude so their waves rotate purely without drift; composite numbers factor into smaller independent relationships, while **primes** are the irreducible relational factors that cannot decompose further.

### 5. Upper Closure (`G₂`) & Projections From the Same Tower (`G2AndProjections.lean`)
At `16D`, the ceiling folds directly back down to the floor. Normalized `16D` zero-divisor pairs `(A, X)` correspond constructively to **`G₂ = Aut(𝕆)`** (`g2_sedenion_zd_correspondence_int`; over `ℤ` this enumerates the exact `1,344`-element discrete triple skeleton inside continuous `14D` `G₂`, cf. [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Fixing the perpendicular triple `(u, v, p)` steps straight down **`G₂ ⊃ Stab_u [SU(3)] ⊃ Stab_uv [SU(2) ≅ S³] ⊃ Stab_uvp [{1}]`** (`G2Stab_uv_action`, `G2Stab_uvp_is_identity`), closing `16D` complementarity (`A ⊥ A'`) back onto complementary `S³` worlds and the `1 ⊥ i` pair at `S¹`.

Finally, the core objects and operations of finite mathematics project directly out of that same unfolded tower `CD`: Boolean bits `S⁰` (`boolToSign_xor/not`), exact scalar arithmetic `R ↪ CD R n` (`scalarToCD_add/mul`), Clifford algebra `Cl(0, 2)` and the `Spin(3) → SO(3)` double cover (`clifford_cl02_relations`, `spin3_double_cover`), isometric embeddings of every finite-dimensional Euclidean space `R^m ↪ CD R m` (`embedRm_linear_injective_isometric`), universal orthogonal embeddings of every finite group `G ↪ O(|G|)` (`cayley_orthogonal_embedding`), alongside the executable Boolean and Turing-step compilers from `J` in Layer 2.

---

## Verify the Proof

```sh
lake build
lake env lean Audit.lean
```

Unbroken linear import chain (`RelationalLaws → QuarterTurn → CayleyDickson → HopfAndSedenions → G2AndProjections`), zero external dependencies:

1. [IdentityGenerator/RelationalLaws.lean](IdentityGenerator/RelationalLaws.lean) — **17 theorems** (zero axioms)
2. [IdentityGenerator/QuarterTurn.lean](IdentityGenerator/QuarterTurn.lean) — **38 theorems** (imports `RelationalLaws`)
3. [IdentityGenerator/CayleyDickson.lean](IdentityGenerator/CayleyDickson.lean) — **96 theorems** (imports `QuarterTurn`)
4. [IdentityGenerator/HopfAndSedenions.lean](IdentityGenerator/HopfAndSedenions.lean) — **67 theorems** (imports `CayleyDickson`)
5. [IdentityGenerator/G2AndProjections.lean](IdentityGenerator/G2AndProjections.lean) — **47 theorems** (imports `HopfAndSedenions`)
- [IdentityGenerator.lean](IdentityGenerator.lean) & [Audit.lean](Audit.lean) — root library and kernel axiom audit of **83 headline theorems** across all 5 layers (**265 total theorems**, **4,070 lines**, zero `sorry`, zero custom axioms).
