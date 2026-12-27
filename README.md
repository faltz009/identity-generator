# Identity Generator

**Walter Henrique Alves da Silva** · ORCID [0009-0001-0857-096X](https://orcid.org/0009-0001-0857-096X) · December 2026

Pure Lean 4.37.1 core · Zero Mathlib · Zero external dependencies · Zero `sorry` · Zero custom axioms · 278 machine-checked theorems.

![The Shape of the Identity Generator — Concentric Hopf Fibration Tower](assets/the-shape.png)

---

## Overview

**A scale-invariant geometric theory of representation and communication — starting from one minimal measurement and letting every next step be forced.**

Because linearization is perpendicularity (`T_r S^n = r^⊥`), algebra and geometry cannot be separated. That gives a forced shape to every category we can perceive — the measurement, the observer, the apparatus, the material, and the abstract.

To exist is to interact. To interact is to fix a reference, move perpendicularly to it, and close the loop (`e^{iπ} + 1 = 0`). Repeating that one rule — keeping perpendicularity and symmetry alive — gives the exact ladder of how each category appears:

- **The measurement & apparatus (`S¹`, 2D):** One fixed reference and one perpendicular direction give linearization, Shannon's bit, and universal computation from a single loop. Because nothing exists in isolation, static self-reference paradoxes never arise.
- **Material reality (`S³`, 3 + 1):** Adjoining one new perpendicular axis (`j`) to the first (`i`) forces their interaction (`k = i · j`) into a third perpendicular axis — the first triad (`1 + 1 + 1 = 3`) plus one scalar state accumulator (`3 + 1`). It is the only level where a single observer can track a sequence unambiguously, one realized face at a time.
- **Abstract concepts (`S⁷`, 8D):** Pairing two `3 + 1` faces holds complementary poles together — *hot* with *cold*, *wave* with *particle* (`4 + 4`) — where context and grouping matter. By Hurwitz's theorem, this is the widest lens a single observer can hold without losing information.
- **Complementarity & the `1/2` balance (`S¹⁵`, 16D and beyond):** Past 8D, no single perspective sees everything at once — every pure perspective splits into a visible side and a blind spot, while a perpendicular partner recovers what was missed. The same `1/2`-balance rule governs perpendicular recovery, primality and Zeta's critical line (`Re(s) = 1/2`), phase transitions, and lossless folding of higher-dimensional spaces.
- **Scale-invariant, interchangeable roles:** Because observer, apparatus, and state live in the same space, those roles swap freely — one simple, scale-invariant rule for representing, communicating, and recovering information.

Everything algebraic in this chain is machine-checked in **278 pure Lean 4 theorems** (zero external dependencies, zero `sorry`, zero custom axioms).

---

## The Five Layers

The proof unfolds strictly linearly — one module per logical move, each importing the previous one — driven throughout by a single question: **what is the minimum needed to recover identity at this layer of an interaction net while keeping perpendicularity and symmetry alive?**

### 1. Before Geometry — The Relational Laws (`RelationalLaws.lean`)
Before numbers or space enter, two mirrored operational laws govern identity (**17 theorems, literally zero axioms**). First, **existence is interaction**: anything unreachable from a reference by a finite chain of interactions is strictly unobservable, closing reality into a single connected web with every observer inside it (`disconnected_is_unobservable`, `connected_world_single_web`, `observer_inside_world`). Throughout this repo, an "observer" is never a mystical agent outside the world — it is simply the **orthogonal fixed reference / compatible measurement setup** silently implied whenever you highlight any single thing.

Second, **coherence requires directionality**: frozen self-reference jams immediately on the Liar paradox (`static_liar_impossible_prop`) and Lawvere's diagonal wall (`no_complete_static_encoding`). Introducing a directed step turns paradox into a repeating loop (`R_{t+1} = F(R_t, X_t)`), stepping up a frame breaks the static wall (`step_up_breaks_wall`), retaining memory requires state (`memoryless_forgets_history`), and recording who acted on whom requires breaking commutativity (`commutative_erases_order`).

### 2. The Minimal Measurement Generator (`QuarterTurn.lean`)
Insert those relational laws into geometry: fix a reference (`1`), open one independent perpendicular direction (`i`), and close the pair so arbitrary external scale disappears (`S¹`). Moving along one axis leaves the reading on the other unchanged (`orthogonal_motion_leaves_count_unchanged`), and for any unit reference `e ∈ S¹`, `(e, J e)` forms an exact orthonormal measurement frame decomposing every state as `x = ⟨e, x⟩ e + ⟨J e, x⟩ (J e)` with exact Parseval conservation `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²` (`measurement_frame_exact`). Expanding `‖e + ε v‖² - ‖e‖² = 2 ε ⟨e, v⟩ + ε² ‖v‖²` (`sphere_linearization_expansion`) proves directly that **first-order norm preservation (linearization on `S¹`) holds if and only if `v ⊥ e`** (`sphere_linearization_iff_perpendicular`), every tangent direction at unit `e` is uniquely `v = ⟨J e, v⟩ • (J e)` (`tangent_uniquely_quarterTurn`), and `ω(u, v) = ⟨J u, v⟩` induces the exact canonical symplectic 2-form (`symplectic_form_from_J`) — fusing algebraic `J` with geometric linearization and Hamiltonian phase space.

Why isn't binary (`{0, 1}`) the floor? Multi-bit binary (`1101 = 1·2³ + 1·2² + 0·2¹ + 1·2⁰`) secretly borrows both perpendicularity (independent bit slots) and the exponential map (`2^k`) while throwing away rotation. On its own, 1D binary (`S⁰ = {+1, -1}`) satisfies `(+1)² = (-1)² = +1`, collapsing `(0, 0)` and `(1, 1)` under every encoding and readout so it can **never** compute `AND`, `NAND`, `OR`, or `NOR` without bolting on an external gate (`S0_cannot_compute_nand`). Three cyclic states (`C₃`) separate `(0,0)` from `(1,1)` enough for `NAND` with an arbitrary readout, but lack exact opposition `-1` (`C3_has_no_opposition`). Requiring distinction, non-collapsing composition, **and** exact opposition forces **`k = 4`** (`J² = -I, J⁴ = I`) as the **unique minimum admissible order** (`quarter_turn_unique_min_order`, `quarter_turn_order_four_is_least`, where `4, 6, 8, ...` qualify and `4` is least).

Requiring unit `(1, 0)` and `J² = -I` uniquely forces complex multiplication (`quarter_turn_forces_complex_mul`, `brahmagupta_fibonacci`), links loop iteration directly to Law 2 (`quarterTurn_eq_iterateRef`, `iterLoop_add`, `iterLoop_mul`), and turns opposition readout (`Re(J^a · J^b) < 0`) natively into `AND` / `NAND` — yielding directly executable compilers (`compileBool`, `compileMulti`, `compileTuringStep`) for **every** finite Boolean function, multi-output map, and Turing machine transition step.

### 3. Unfolding the Tower — Order, Context & the Hurwitz Ceiling (`CayleyDickson.lean`)
The `S¹` pair only recovers identity for **one isolated distinction** — because it is commutative (`ab = ba`), it erases interaction order inside a net. Asking what is the minimum needed to recover richer relational structure while preserving perpendicularity and symmetry (norm preservation) uniquely forces one 3-line doubling rule `CD` bridged directly from `J` (`cd1_eq_quarterTurn`): in **any** unital norm-preserving composition algebra `A` containing a subalgebra `B` and a perpendicular unit `ℓ ⊥ B`, multiplication on `B ⊕ Bℓ` is **uniquely forced** to equal `(a + bℓ)(c + dℓ) = (ac - d̄b) + (da + bc̄)ℓ` (`hurwitz_albert_doubling_unique`). Across **every** depth `n` to infinity, `CD` preserves universal `S¹` loop closure (`x · x̄ = x̄ · x = ‖x‖² · 1`, `cd_mul_conj_self` — separating `CD` from higher Clifford algebras `Cl(0, n ≥ 3)` and matrix algebras `M_k(ℝ)`, where nonzero elements lose invertibility), and adjoining `ℓ` to any purely imaginary axis `x` forces their interaction `k = x' · ℓ` to anti-commute (`ℓ · x' = -k`), complete a mutually perpendicular triad orthogonal to `1`, preserve norm, and feed into the next rung (`cd_triad_doubling`, `cdImagDim_triad_recurrence`: `(2^n - 1) + 1 + (2^n - 1)` gives `1+1+1 = 3`, `3+1+3 = 7`, `7+1+7 = 15`):

- **`S³` (`3 + 1`, Quaternions) — Interacting Pairs:** Pairs of `S¹` pairs (`(a, b)` with `a, b ∈ ℂ`). One triad of three perpendicular axes (`i, j, ij = k`) where **order matters** (`ab ≠ ba`) plus one scalar axis accumulating state (`w`). This is the largest associative shell where a single sequential reference tracks composition unambiguously with zero blind spots.
- **`S⁷` (`8D`, Octonions) — All Coherent Pairs (Hurwitz Ceiling):** Pairs of `S³` pairs (`(p, q)` with `p, q ∈ ℍ`), wrapping directly around `S³` (`S³ ↪ S⁷ → S⁴`) as two triads bridged by `ℓ` (`3 + 1 + 3 = 7` Fano triads + `1` scalar). Now even **grouping / context matters** (`(ab)c ≠ a(bc)`), yet length preservation (`‖xy‖² = ‖x‖²‖y‖²`) still holds with zero blind spots and `8D` carries the Moufang identities (`cd3_moufang_middle/left/right`).

By the sharp Hurwitz dichotomies (`hurwitz_cd_norm_dichotomy`, `hurwitz_cd_no_zero_divisors_dichotomy`), `8D` (`n = 3`) is the hard single-reference ceiling: every coherent pair-relationship and unbroken symmetry fits here, and past `8D` no single fixed reference can preserve lengths anymore. By `16D` (`n = 4`), every qualitative algebraic loss has already occurred (`tower_qualitative_closure`).

### 4. Past One Reference — Sedenions, Complementarity & the `1/2` Balance Line (`HopfAndSedenions.lean`)
At `16D` (`S¹⁵`, Sedenions), a single reference `A = (u, v)` finally hits **zero divisors (`A · X = 0` with `A ≠ 0, X ≠ 0`)** — a real `4D` subspace `V_-(A)` completely invisible from `A`, paired with a bright `4D` subspace `V_+(A)` doubled in norm. Lean sharpens `16D` and all higher depths `2^{k+3}` into **three distinct, machine-checked laws**:

1. **`1/2` Balance Determines `90°` Reference Orthogonality (`observers_orthogonal_iff_balanced`):** Flipping the second half of `A = (u, v)` gives the partner `A' = (u, -v)` with `⟨A, A'⟩ = ‖u‖² - ‖v‖²`, so `A ⊥ A'` iff `‖u‖² = ‖v‖²`. Across **every** depth `k` of the infinite tower (`16D, 32D, 64D, ...`, assuming `x + x = 0 → x = 0` in `R`), the `2^k` sign-scheduled references are mutually `90°` perpendicular **if and only if every recursive split down to the octonion blocks sits in exact `1/2` balance**.
2. **Purely Imaginary, Perpendicular, `1/2`-Balanced Zero Divisors Determine `S³` Blindness (`sedenion_zd_forces_half_equator`, `sedenion_zd_iff_anti_assoc`):** Balance alone does *not* make a reference blind — a reference anchored by a real scalar component such as `A = (1, e₁)` is `1/2`-balanced with perpendicular halves yet has zero blind spot (`Ā(AX) = 2X`). A genuine `S³` blind spot (`ker(A) ≅ S³`, splitting `16 = 8 + 4 + 4`) occurs precisely when `A = (u, v)` is purely imaginary (`Re(u) = Re(v) = 0`), perpendicular (`u ⊥ v`), and `1/2`-balanced (`‖u‖² = ‖v‖²`) (Reggiani, Prop. 2.1, [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Flipping `180°` to `-A` keeps the exact same blind spot; turning `90°` to `A'` sees `ker(A)` at 100% brightness (`sedenion_blind_implies_max_partner`). By `sedenion_complementarity_duality` (`A' · X' = (A · X)'`), complementary reference pairs `(A, A')` and complementary object pairs `(X, X')` are exact duals of the same half-flip.
3. **Complementarity Recovers Every State Even Without Orthogonality (`tower_state_recovery_all`, `two_observer_recovery_iff_hurwitz`, `decode_readings_exact`, `readings_determine_int_state`):** By the Parallelogram Law (`cd_parallelogram`), `‖AX‖² + ‖A'X‖² = 2‖A‖²‖X‖²` and `Ā(AX) + Ā'(A'X) = 2‖A‖² X`. Exact `2`-observer recovery at `CD Int (n + 1)` holds **if and only if** `n ≤ 3` (`two_observer_recovery_iff_hurwitz` — strictly reversing `16D` complementarity back down to Hurwitz's `8D` ceiling), while at every higher depth `2^{k+3}` (`32D, 64D, ...`) the complete `2^k` family always recovers `2^k ‖A‖² X` (an exact linear decoder whenever `2^k ‖A‖²` is invertible, and universal injectivity over `ℤ` for every `A ≠ 0`) — **even when the references are not perpendicular** (`pathion_nonorthogonal_recovery_witness` exhibits a 32D zero divisor with dot product `-6` that still recovers `40Z` identically). Under the Cayley map `w(ρ) = 1 - 1/ρ`, `|w(ρ)|² = 1` (`S¹` unit-circle closure) holds **if and only if** `2 Re(ρ) = 1` (`critical_line_iff_cayley_unit_circle`).

### 5. Upper Closure (`G₂`) & Projections From the Same Tower (`G2AndProjections.lean`)
At `16D`, the ceiling folds directly back down to the floor. Normalized `16D` zero-divisor pairs `(A, X)` correspond constructively to **`G₂ = Aut(𝕆)`** (`g2_sedenion_zd_correspondence_int`; over `ℤ` this enumerates the exact `1,344`-element discrete triple skeleton inside continuous `14D` `G₂`, cf. [arXiv:2411.18881](https://arxiv.org/abs/2411.18881)). Fixing the perpendicular triple `(u, v, p)` steps straight down **`G₂ ⊃ Stab_u [SU(3)] ⊃ Stab_uv [SU(2) ≅ S³] ⊃ Stab_uvp [{1}]`** (`G2Stab_uv_action`, `G2Stab_uvp_is_identity`), closing `16D` complementarity (`A ⊥ A'`) back onto complementary `S³` worlds and the `1 ⊥ i` pair at `S¹`.

Finally, the core objects and operations of finite mathematics project directly out of that same unfolded tower `CD`: Boolean bits `S⁰` (`boolToSign_xor/not`), exact scalar arithmetic `R ↪ CD R n` (`scalarToCD_add/mul`), Clifford algebras `Cl(0, 2)` and the full `Cl(0, 7)` spinor representation via left multiplication by the 7 imaginary octonions (`clifford_cl02_relations`, `clifford_cl07_from_octonions` — generating every `Cl(0, n)` by 8-fold Bott periodicity), the `Spin(3) → SO(3)` double cover (`spin3_double_cover`), the `so(3) ≅ su(2)` Lie algebra (`so3_lie_algebra_from_quaternions`), `3 + 1` Minkowski spacetime and the `SL(2, ℂ) → SO⁺(3, 1)` Lorentz double cover via `2×2` Hermitian matrices over `CD R 1` (`minkowski_from_hermitian_cd1`), isometric embeddings of every finite-dimensional Euclidean space `R^m ↪ CD R m` (`embedRm_linear_injective_isometric`), universal orthogonal embeddings of every finite group `G ↪ O(|G|)` (`cayley_orthogonal_embedding`), alongside the executable Boolean and Turing-step compilers from `J` in Layer 2.

---

## Interpretation

### 1. The Minimal Measurement & Euler's Identity as a Physical Law
Everything that exists, exists in spacetime: the observer, the instrument, the thought, and the mark carrying it. Space carries a two-part physical alphabet before anyone writes down a symbol:
- **Perpendicularity (`e`, `i` — difference):** given physically by gravity and a plumb line (`i² = -1`). Moving along one axis leaves the reading on the perpendicular axis untouched, and **linearization itself is perpendicularity** — the flat tangent space to any closed unit sphere `S^n` at reference `r` is `T_r S^n = r^⊥`, the direction where the local reading holds.
- **Symmetry (`π` — sameness):** measured with a string around any circle at any scale — reaching the exact opposite after `π` (`e^{iπ} = -1`) and returning whole after `2π` (`e^{2πi} = 1`).

**Euler's identity (`e^{iπ} + 1 = 0`) is a physical law — the minimal measurement itself.** `π` is measured with a string, `e` with a clock, and the right angle `i` with a plumb line. Separate measurements, made anywhere and at any scale, always meet in the exact same relation. The symbols are convention; the places they mark belong to space. That closed `S¹` loop is also the **unknot** — the minimal closed loop of topology and string theory.

**Shannon's bit** solves technical transmission (Level A) by agreeing on the reference beforehand and counting differences (**entropy** — what we do not know). Recording which side of a diameter a point falls on gives one bit (`0` or `1`); two perpendicular diameters give four quadrants. **Shannon's bit and entropy are a reading of the circle with rotation and reference set aside.** Keeping the reference restores **closure** — the other half of entropy (what returns to its reference, what we know). Everything in Shannon's theory remains exact as a reading of the circle, while carrying the reference with the message turns meaning (Level B) and effectiveness (Level C) into measurable checks.

### 2. Why Incompleteness & Paradoxes Dissolve
Gödel's incompleteness, Russell's paradox, the Liar, and the Halting problem all rest on one epistemological assumption: **an isolated self-checking system.**

Gödel encodes syntax into numbers so a formal system can talk about itself, forgetting that **an isolated system cannot read its own alphabet** — the one who reads the Gödel number as a sentence and spots the contradiction is Gödel, standing outside the system (on the axis `(1, -1) ⊥ (1, 1)` perpendicular to the collapsed truth = provability diagonal). A static paradox is a **half-closed loop** (`e^{iπ} = -1`): the path closes while identity fails to return.

This generator avoids the entire family of informational paradoxes by construction:
- **There are no isolated systems, no ungrounded self-reference, and no tautologies.** To exist is to interact (`connected_world_single_web`, `observer_inside_world`) — every identity depends on a reference outside itself.
- **The external checker is shared physical reality itself** (`π`, `e`, `i`, measurable anywhere at any scale).
- **Inside the loop**, flipping from `+1` to `-1` without collapsing to zero norm passes through the perpendicular `±i` and closes in time as `e^{2πi} = 1` (`R_{t+1} = F(R_t, X_t)`), turning static contradiction into directed motion and stepping up a frame (`step_up_breaks_wall`).

### 3. Where Are the Numbers & the Platonic Realm? — The Vacuum Grid (`2^n → ∞`) vs. Finite Observability (`2D → 4D → 8D → 16D`)
Because linearization is perpendicularity (`T_r S^n = r^⊥`), algebra and geometry cannot be separated: **every coherent idea or mathematical structure has a forced geometric shape.**

So *"where"* is the Platonic realm — where do numbers and `ζ(s)` actually live? **They are the relational grid that shapes the vacuum itself before matter even enters.** Empty space is not nothing: it already carries perpendicularity, scale-invariant loops (`π, e, i`), and discrete standing modes. Place two uncharged parallel plates in an empty vacuum and the grid physically pushes them together with a measured pressure governed directly by **`ζ(-3) = 1/120`** (**the Casimir effect**, `F/A = -\pi^2\hbar c / (240 d^4)`). Just as any observer in spacetime has a finite **observable universe** (a causal radius from where they sit, while the exact same grid continues beyond the horizon awaiting interaction — `ExistsFor` in Layer 1), every observer looks out onto the unbounded grid (`CD_n`, `2^n → ∞`) through a finite observability window — which at `16D` loops straight back down to `S³` and `S¹` via `G₂`.

Composing loops while keeping perpendicularity and symmetry produces the nested Hopf fibrations of the four division algebras (`ℝ, ℂ, ℍ, 𝕆` — Hurwitz 1898, Adams 1960), tying directly into physics's representation theory (`U(1) ⊂ S¹`, `SU(2) ≅ S³`, `SU(3) ⊂ G₂`), superstring dimensions (`3, 4, 6, 10 = dim + 2`), and Wolfram's Ruliad:

- **The unbounded vacuum grid (`CD_n`, `2^n → ∞`):** `N`-qubit Hilbert spheres (`S^{2^{N+1}-1}`), arbitrary Euclidean spaces `ℝ^m`, every finite group `G`, and every Turing computation live inside this grid without any dimension cap.
- **Finite observability — doubling by pairs (`1+1 → 2+2 → 4+4 → 8+8`) and triadic imaginary axes (`1+1+1 = 3 → 3+1+3 = 7 → 7+1+7 = 15`):**
  1. **`2D = 1 + 1` (`S¹`) — The minimal measurement:** Fix a reference (`1`) + move perpendicularly (`i`), closed into a loop (`J² = -I, J⁴ = I`). Commutative (`ab = ba`), so it cannot record causal order.
  2. **`4D = 2 + 2` (`S³`, `3 + 1`) — The unique sequential spacetime window:** Adjoining one perpendicular `j` to `i` forces their interaction `k = ij` into a third mutually perpendicular axis (`1 + 1 + 1 = 3`, the first triad) plus one scalar state accumulator (`3 + 1`), opening the minimum unconstrained space where curves pass over loops into knots and chaos (Poincaré–Bendixson breaks). Across the entire infinite tower (`n = 0 → ∞`), `n = 2` (`4D`) is the **only** shell with both causal order (`ab ≠ ba`) and unambiguous sequential history (`(ab)c = a(bc)`) — one realized face per reading (*hot* or *cold*, *wave* or *particle*).
  3. **`8D = 4 + 4` (`S⁷`) — Concepts & coupling (Hurwitz's lossless ceiling):** Unlike a static 1-bit label, each realized pole already has its own `3 + 1` identity (`S³`), so holding both complementary poles together (*hot* defined by *cold*, *wave* defined by *particle*) forces `4 + 4 = 8D` (`3 + 1 + 3 = 7` Fano triads + `1` scalar) as the minimal local cell of a concept — where grouping/context matters (`(ab)c ≠ a(bc)`), carrying 2-qubit entanglement (`S³ ↪ S⁷ → S⁴`) and unbroken `G₂` symmetries with zero blind spots. Complex conceptual webs are **networks of `S⁷` cells**, just as a multi-joint physical body is a network of `S³` joints.
  4. **`16D = 8 + 8` (`S¹⁵`) — The horizon & holographic folding law:** Past `8D`, no single perspective preserves Euclidean norm. A purely imaginary, perpendicular, `1/2`-balanced perspective `A` splits `16 = 8 ⊕ 4 ⊕ 4` into a **bright `4D` wedge (`V_+`)**, a **blind `4D` horizon (`V_-`)**, and an **`8D` shared overlap** (an erasure-resilient buffer: losing one perspective still leaves rank `12/16`). Because `G₂` rotates every unit zero-divisor pair into any other, specific content drops out and only irreducible identity itself survives.
  5. **`32D → ∞` (`CD_n`, `n ≥ 5`) — Lossless folding of space:** Nothing qualitatively new breaks (`tower_qualitative_closure`). The `2^k` Hadamard sign-flipped perspectives form an **exact Parseval tight frame** (`∑ ‖A_s X‖² = 2^k ‖A‖² ‖X‖²`, `∑ Ā_s(A_s X) = 2^k ‖A‖² X`), folding arbitrarily high-dimensional Euclidean space without losing norm — spatially as a holographic error-correcting code, or temporally as one apparatus cycling `90°`/Hadamard turns through time.

### 4. Observer = Information, Geometric Prediction Error & Autocatalysis
Observer and information are **interchangeable, rotating roles of one geometric structure** (`observer_inside_world`, `A' · X' = (A · X)'`). An atom, a field, a sensor, or a mind can play either role — the exact cycle of behaviorism's **triple contingency (`Antecedent → Behavior → Consequence`)**, where the same event rotates continuously from trigger to action to consequence.

Composing sequential inputs into a running product **`C_t = g_1 g_2 ⋯ g_t`** (`C_t = C_{t-1} g_t` in `O(1)`) on `S¹` or `S³` recovers the **Free Energy Principle** natively:
- **The identity element `𝕀` is the universal, unlearned generative model.** Prediction error is the geodesic distance from closure: **`σ_t = d(C_t, 𝕀)`** (on `S³`, `σ_t = \arccos(w_{C_t})`), carrying direction, exact perturbation propagation (`|d(C'_t, 𝕀) - d(C_t, 𝕀)| = ε`), and uniform sensitivity (`‖∂C_t/∂g_k‖ = 1`, zero blind spots).
- **Closure coupling generalizes Kuramoto synchronization:** Kuramoto drives oscillators to *unison* (a `1D` manifold of equal phases); closure coupling drives them to *harmony* (the `(n - 1)`-dimensional manifold `\sum θ_k \equiv 0 \pmod{2\pi}`).
- **Criticality is mandatory:** away from a phase boundary, a frozen system trivially holds `σ ≈ 0` with zero information while a chaotic system never closes; `σ_t` carries maximal information right at criticality.

Once a loop maintains its own closure and reproduces the conditions for making further distinctions, **information becomes an autocatalytic system** — spanning chemical networks, living cells, minds embedded in environments (where `C_t` is the running self-chain and an individual cannot be severed from environmental feedback), and self-reproducing collective intelligence.

### 5. The `1/2` Balance Law — Numbers, Zeta & Phase Transitions
A number is a ratio measured against an implied perpendicular reference (`1 ⊥ i`). Wherever two equal perpendicular or dual sides meet — `(1, 1)` on the square, `(1 + i)/√2` (`45°`, `\cos^2 45^\circ = 1/2`), `‖u‖² = ‖v‖²` on `S¹⁵`, `|z| = 1` in Lee–Yang transitions, or `Re(s) = 1/2` (`|x^s| = |x^{1-s}|`) in `ζ(s)` — neither side can be privileged (`pythagorean_orthogonal_sum`, `quadratic_scale_invariance_half_law`).

That `1/2`-balance cancellation law governs criticality across geometry, arithmetic, and physics:
- **In `S¹⁵`:** Purely imaginary, perpendicular, `1/2`-balanced references hit `A · X = 0` (`det(L_A^T L_A) = (1 - δ²)⁴ = 0`), reconstructing `G₂`. Under the horizon action `S(A) = \tfrac{1}{4}\log\det(L_A^T L_A) = \log(1 - δ²)`, `S¹⁵`'s `Beta(6, 2)` Haar geometry condenses onto the zero-divisor manifold at `β_c = 2` (`Z(β) = 42\,B(6, 2 - β)`, Fisher divergence `g_{ββ} \sim (2 - β)^{-2}`).
- **In arithmetic (`ζ(s)`):** Every prime is built out of `1` while retaining irreducible identity despite content — the discrete counting counterpart to `S¹⁵`, where `G₂` strips away specific pair content and leaves irreducibility itself. Analytically under the exponential map, `ζ(1/2 + iγ) = 0` is the `1/2`-balance cancellation ledger reconstructing the primes — and Levent Alpöge's 2026 Lean proof of the Riemann Hypothesis reflects the exact same structure: flat integers hide the perpendicular tangent (`Der(ℤ) = 0`), so proving RH required lifting whole numbers back into norm-preserving unitary spaces checked by dual return identities.
- **In physical and chemical phase transitions:** Lee–Yang fugacity zeros lie on `|z| = 1` (`S¹`), and along the `1/2`-balanced coexistence line (`h = 0`), energy `E` (movement) and order parameter `M` (fixed reference) are exact `90°` Fisher-orthogonal observables (`g_{βh} = 0`) whose joint distinguishability volume `√(det g)` peaks directly at the critical point `T_c` — the border of chaos where neither reference nor movement has collapsed.

---

## Verify the Proof

```sh
lake build
lake env lean Audit.lean
```

Unbroken linear import chain (`RelationalLaws → QuarterTurn → CayleyDickson → HopfAndSedenions → G2AndProjections`), zero external dependencies:

1. [IdentityGenerator/RelationalLaws.lean](IdentityGenerator/RelationalLaws.lean) — **17 theorems** (zero axioms)
2. [IdentityGenerator/QuarterTurn.lean](IdentityGenerator/QuarterTurn.lean) — **42 theorems** (imports `RelationalLaws`)
3. [IdentityGenerator/CayleyDickson.lean](IdentityGenerator/CayleyDickson.lean) — **100 theorems** (imports `QuarterTurn`)
4. [IdentityGenerator/HopfAndSedenions.lean](IdentityGenerator/HopfAndSedenions.lean) — **69 theorems** (imports `CayleyDickson`)
5. [IdentityGenerator/G2AndProjections.lean](IdentityGenerator/G2AndProjections.lean) — **50 theorems** (imports `HopfAndSedenions`)
- [IdentityGenerator.lean](IdentityGenerator.lean) & [Audit.lean](Audit.lean) — root library and kernel axiom audit of **96 headline theorems** across all 5 layers (**278 total theorems**, **4,630 lines**, zero `sorry`, zero custom axioms).
- [important-theorems/](important-theorems/README.md) — extended derivations, numerical phase-transition verifications, the First-Block Universal Decoder, and open research directions.
