import IdentityGenerator.RelationalLaws

/-!
# Layer 2 — Minimum to Recover One Distinction (`J`, the Closed Measurement Frame)

Layer 1 established that existence is interaction and coherence requires directionality:
whenever you name a single thing, you silently hold an **orthogonal reference** fixed.
This module proves the **minimum** structure needed to recover identity for **one
distinction** (before interaction order or multi-body context enter): the **quarter-turn
`J (a, b) = (-b, a)`** (`J² = -I`, `J⁴ = I`) on `Pair R := R × R`.

Every compiler (`compileBool`, `compileMulti`, `compileTuringStep`) is directly executable (no `Classical.choose`):

1. **Unique Minimum Admissible Order (`k = 4`; `1`, `S⁰`, and `C₃` Fail):**
   - `trivial_no_distinction`: A 1-state world (`Unit`) cannot make any distinction.
   - `S0_cannot_compute_nand/and/or/nor`: 1D binary (`S⁰ = {+1, -1}`, order 2) has
     `(+1)² = (-1)² = +1`, collapsing `(0,0)` and `(1,1)` under every encoding and
     readout so it is trapped in `XOR` parity.
   - `C3_has_no_opposition`: Order-3 rotation (`C₃`) breaks `(0,0)=(1,1)` but lacks
     exact opposition (`-1`).
   - `quarter_turn_unique_min_order`: On any cyclic step space `Fin k`, having
     (i) distinction (`∃ g ≠ 0`), (ii) non-collapsing composition (`∃ g ≠ 0, g+g ≠ 0`),
     and (iii) exact opposition (`∃ m ≠ 0, m+m = 0`) holds **iff `4 ≤ k ∧ k % 2 = 0`** —
     whose unique minimum admissible order is **`k = 4`** (`J`).

2. **The Closed Measurement Frame, Linearization & Forced Complex Multiplication:**
   - `J_orthogonal`, `J_preserves_norm`, `J_sq_neg`, `J_fourth_id`.
   - `measurement_frame_exact`: Any unit reference `e` (`‖e‖² = 1`) and its quarter-turn
     `J e` form an exact orthonormal measurement frame decomposing every state
     `x = ⟨e, x⟩ e + ⟨J e, x⟩ (J e)` with exact Parseval conservation
     `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²`.
   - `sphere_linearization_expansion`, `sphere_linearization_iff_perpendicular`,
     `tangent_uniquely_quarterTurn`: First-order norm preservation on `S¹`
     (`‖e + ε v‖² = ‖e‖² + ε² ‖v‖²`) holds **iff** `v ⊥ e`, and every tangent direction
     at unit `e` is uniquely `v = ⟨J e, v⟩ • (J e)` — unifying algebraic `J` with geometric
     linearization (`T_e S¹ = span(J e)`).
   - `quarter_turn_forces_complex_mul` & `brahmagupta_fibonacci`: Requiring unit `(1, 0)`
     and `J² = -I` uniquely forces complex multiplication and norm preservation.
   - `iterLoop_add`, `iterLoop_mul`, `quarterTurn_completed_laps`: Counting = completed
     `J⁴` loop returns, addition = sequential concatenation, multiplication = nested loops.

3. **Constructive Operational Universality (Executable Compilers):**
   - Encoding `0 ↦ (1, 0)` and `1 ↦ (0, 1)`, composing via `complexMul`, and reading
     opposition (`Re < 0`) natively implements `AND` and `NAND`.
   - `compileBool`, `compileMulti`, `compileTuringStep`: Constructively compiles EVERY
     finite Boolean function, EVERY multi-output map, and EVERY finite-state / Turing
     machine transition table directly into pure quarter-turn `J`-circuits!
-/

namespace IdentityGenerator.QuarterTurn

open Lean.Grind

abbrev Pair (R : Type) := R × R

def pairAdd {R : Type} [CommRing R] (u v : Pair R) : Pair R :=
  (u.1 + v.1, u.2 + v.2)

def pairNeg {R : Type} [CommRing R] (v : Pair R) : Pair R :=
  (-v.1, -v.2)

def pairScale {R : Type} [CommRing R] (c : R) (v : Pair R) : Pair R :=
  (c * v.1, c * v.2)

def pairDot {R : Type} [CommRing R] (u v : Pair R) : R :=
  u.1 * v.1 + u.2 * v.2

def pairNormSq {R : Type} [CommRing R] (v : Pair R) : R :=
  pairDot v v

/-- The quarter-turn generator (`90°` perpendicular step, algebraic form of `i`). -/
def J {R : Type} [CommRing R] (v : Pair R) : Pair R :=
  (-v.2, v.1)

/-! ## 1. Unique Order-4 Minimality (`1`, `S⁰`, `C₃` Fail; `k = 4` Is Unique Minimum) -/

/-- A 1-element world (`Unit`) has zero distinguishability. -/
theorem trivial_no_distinction (e : Bool → Unit) : e false = e true := by
  cases e false; cases e true; rfl

/-- The 1D unit sphere `S⁰ = {+1, -1}` (binary sign group). -/
abbrev S0Sign := { s : Int // s = 1 ∨ s = -1 }

def s0Mul (a b : S0Sign) : S0Sign :=
  ⟨a.1 * b.1, by rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> simp [ha, hb]⟩

theorem s0Mul_self_eq_one (s : S0Sign) : s0Mul s s = ⟨1, Or.inl rfl⟩ := by
  apply Subtype.ext
  rcases s.2 with h | h <;> simp [s0Mul, h]

/-- Under ANY encoding `e : Bool → S⁰` and ANY readout `r : S⁰ → Bool`,
    `(false, false)` and `(true, true)` collide identically (`(+1)² = (-1)² = +1`). -/
theorem S0_cannot_separate_diag (e : Bool → S0Sign) (r : S0Sign → Bool) :
    r (s0Mul (e false) (e false)) = r (s0Mul (e true) (e true)) := by
  rw [s0Mul_self_eq_one, s0Mul_self_eq_one]

theorem S0_cannot_compute_nand :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_and :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_or :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

theorem S0_cannot_compute_nor :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

/-- Order-3 rotations (`C₃`) lack exact opposition (`-1`). -/
theorem C3_has_no_opposition : ¬ ∃ x : Fin 3, x ≠ 0 ∧ x + x = 0 := by
  rintro ⟨⟨v, hv⟩, hne, hsum⟩
  have hval : (v + v) % 3 = 0 := congrArg Fin.val hsum
  have hne0 : v ≠ 0 := fun h => hne (Fin.ext h)
  omega

/-- Operational requirements directly on a cyclic step group of order `k`:
    1. Distinction: a non-identity step exists (`0 < g < k`).
    2. Symmetry-breaking composition: a non-identity step does not immediately
       collapse back to identity on self-composition (`(g + g) % k ≠ 0`, avoiding `S⁰` collapse).
    3. Exact opposition: an exact involution exists (`0 < m < k` with `(m + m) % k = 0`). -/
def HasCyclicDistinction (k : Nat) : Prop :=
  ∃ g : Nat, 0 < g ∧ g < k

def HasNonCollapsingStep (k : Nat) : Prop :=
  ∃ g : Nat, 0 < g ∧ g < k ∧ (g + g) % k ≠ 0

def HasCyclicOpposition (k : Nat) : Prop :=
  ∃ m : Nat, 0 < m ∧ m < k ∧ (m + m) % k = 0

/-- **Unique Order-4 Minimality Theorem (Zero Hand-Fed Inequalities):**
    Distinction + non-collapsing composition + exact opposition hold simultaneously
    **if and only if `4 ≤ k ∧ k % 2 = 0`**, whose unique minimum is **`k = 4`** (`J`). -/
theorem quarter_turn_unique_min_order (k : Nat) :
    (HasCyclicDistinction k ∧ HasNonCollapsingStep k ∧ HasCyclicOpposition k) ↔
      (4 ≤ k ∧ k % 2 = 0) := by
  constructor
  · rintro ⟨_, ⟨g, hg0, hgk, hgnc⟩, ⟨m, hm0, hmk, hmod⟩⟩
    have h2m : m + m = k := by
      have hdvd : k ∣ (m + m) := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; omega
      have hq2 : q < 2 := Decidable.byContradiction fun hge => by
        have h2 : 2 ≤ q := by omega
        have hmul : k * 2 ≤ k * q := Nat.mul_le_mul_left k h2
        omega
      have hq1 : q = 1 := by omega
      subst hq1; simp at hq; exact hq
    have hk_ne2 : k ≠ 2 := by
      intro hk2; subst hk2
      have hg1 : g = 1 := by omega
      subst hg1; exact hgnc (by decide)
    omega
  · rintro ⟨hk4, heven⟩
    refine ⟨⟨1, by omega, by omega⟩, ⟨1, by omega, by omega, ?_⟩,
            ⟨k / 2, by omega, by omega, ?_⟩⟩
    · have h2lt : 2 < k := by omega
      rw [Nat.mod_eq_of_lt h2lt]; omega
    · have hsum : k / 2 + k / 2 = k := by omega
      rw [hsum, Nat.mod_self]

theorem quarter_turn_order_four_is_least (k : Nat)
    (h : HasCyclicDistinction k ∧ HasNonCollapsingStep k ∧ HasCyclicOpposition k) :
    4 ≤ k :=
  ((quarter_turn_unique_min_order k).mp h).1

/-! ## 2. The Four Fundamental Laws of `J` & Exact Measurement Frame -/

/-- Perpendicularity: moving along `J v` has zero projection along `v`. -/
theorem J_orthogonal {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 := by
  simp only [pairDot, J]; grind

/-- Identity preservation: a quarter-turn preserves squared length. -/
theorem J_preserves_norm {R : Type} [CommRing R] (v : Pair R) :
    pairNormSq (J v) = pairNormSq v := by
  simp only [pairNormSq, pairDot, J]; grind

/-- Two perpendicular steps produce exact opposition (`J² = -I`, `i² = -1`). -/
theorem J_sq_neg {R : Type} [CommRing R] (v : Pair R) :
    J (J v) = pairNeg v := by
  rcases v with ⟨a, b⟩; simp only [J, pairNeg]

/-- Four perpendicular steps close the loop identically (`J⁴ = I`, `i⁴ = 1`). -/
theorem J_fourth_id {R : Type} [CommRing R] (v : Pair R) :
    J (J (J (J v))) = v := by
  rcases v with ⟨a, b⟩; simp only [J, Prod.mk.injEq]; grind

/-- Distinguishing the three fundamental operations: perpendicularity, opposition, return. -/
theorem three_operations_profile {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 ∧
    pairDot v (pairNeg v) = - pairNormSq v ∧
    pairDot v v = pairNormSq v := by
  simp only [pairNormSq, pairDot, J, pairNeg]; grind

theorem perpendicular_distinct_from_return_and_opposite (v : Pair Int)
    (hne : v ≠ (0, 0)) :
    J v ≠ v ∧ J v ≠ pairNeg v := by
  rcases v with ⟨a, b⟩
  simp only [J, pairNeg, ne_eq, Prod.mk.injEq] at *
  omega

/-- **Exact Measurement Frame Decomposition & Parseval Conservation:**
    Fixing ANY unit reference `e` (`‖e‖² = 1`), the quarter-turn `J e` forms an exact
    orthonormal measurement frame: every state `x` decomposes identically as
      `x = ⟨e, x⟩ • e + ⟨J e, x⟩ • (J e)`
    with exact length conservation `‖x‖² = ⟨e, x⟩² + ⟨J e, x⟩²`. -/
theorem measurement_frame_exact {R : Type} [CommRing R]
    (e x : Pair R) (he : pairNormSq e = 1) :
    pairDot e (J e) = 0 ∧
    pairNormSq (J e) = 1 ∧
    pairAdd (pairScale (pairDot e x) e) (pairScale (pairDot (J e) x) (J e)) = x ∧
    pairNormSq x = pairDot e x * pairDot e x + pairDot (J e) x * pairDot (J e) x := by
  rcases e with ⟨e0, e1⟩
  rcases x with ⟨x0, x1⟩
  simp only [pairNormSq, pairDot] at he
  simp only [J, pairDot, pairNormSq, pairAdd, pairScale, Prod.mk.injEq]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩ <;> grind

/-- **Linearization on the Closed Sphere (`‖e + ε v‖² - ‖e‖² = 2 ε ⟨e, v⟩ + ε² ‖v‖²`):**
    Expanding a displaced reference `e + ε v` separates first-order (linear) norm drift
    `2 ε ⟨e, v⟩` from second-order (curvature) drift `ε² ‖v‖²`. -/
theorem sphere_linearization_expansion {R : Type} [CommRing R]
    (e v : Pair R) (ε : R) :
    pairNormSq (pairAdd e (pairScale ε v)) - pairNormSq e =
      2 * ε * pairDot e v + ε * ε * pairNormSq v := by
  rcases e with ⟨e0, e1⟩
  rcases v with ⟨v0, v1⟩
  simp only [pairNormSq, pairDot, pairAdd, pairScale]
  grind

/-- **Perpendicularity ⟺ First-Order Linearization on `S¹`:**
    Assuming `2`-cancellation (`x + x = 0 → x = 0`), a direction `v` preserves the norm
    of `e` to first order (`‖e + ε v‖² = ‖e‖² + ε² ‖v‖²` for all `ε`) **if and only if**
    `v` is perpendicular to `e` (`⟨e, v⟩ = 0`). -/
theorem sphere_linearization_iff_perpendicular {R : Type} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0)
    (e v : Pair R) :
    (∀ ε : R, pairNormSq (pairAdd e (pairScale ε v)) =
      pairNormSq e + ε * ε * pairNormSq v) ↔ pairDot e v = 0 := by
  constructor
  · intro h
    have h1 := h 1
    have hexp := sphere_linearization_expansion e v 1
    have h2dot : pairDot e v + pairDot e v = 0 := by
      have hmul : 2 * (1 : R) * pairDot e v = 0 := by grind
      grind
    exact h2 (pairDot e v) h2dot
  · intro hperp ε
    have hexp := sphere_linearization_expansion e v ε
    rw [hperp] at hexp
    grind

/-- **Tangent Space Uniqueness (`T_e S¹ = span(J e)`):**
    At any unit reference `e` (`‖e‖² = 1`), every perpendicular/tangent direction `v`
    (`⟨e, v⟩ = 0`) is uniquely a scalar multiple of the quarter-turn `J e`:
    `v = ⟨J e, v⟩ • (J e)`. Thus algebraic `J` *is* the linearization of the circle. -/
theorem tangent_uniquely_quarterTurn {R : Type} [CommRing R]
    (e v : Pair R) (he : pairNormSq e = 1) (hperp : pairDot e v = 0) :
    v = pairScale (pairDot (J e) v) (J e) := by
  have hframe := (measurement_frame_exact e v he).2.2.1
  rw [hperp] at hframe
  rcases e with ⟨e0, e1⟩
  rcases v with ⟨v0, v1⟩
  simp only [pairAdd, pairScale, J, pairDot, Prod.mk.injEq] at hframe ⊢
  grind

/-- Canonical symplectic 2-form induced directly by the quarter-turn generator:
    `ω(u, v) = ⟨J u, v⟩` (the phase-space area form of Hamiltonian mechanics). -/
def sympForm {R : Type} [CommRing R] (u v : Pair R) : R :=
  pairDot (J u) v

/-- **Symplectic Geometry Directly From `J`:**
    `ω(u, v) = ⟨J u, v⟩` is alternating (`ω(u, u) = 0`), skew-symmetric (`ω(u, v) = -ω(v, u)`),
    bilinear, `J`-invariant (`ω(Ju, Jv) = ω(u, v)`), and non-degenerate (`ω((1,0), (0,1)) = 1`). -/
theorem symplectic_form_from_J {R : Type} [CommRing R] (r : R) (u v w : Pair R) :
    sympForm u u = 0 ∧
    sympForm u v = -sympForm v u ∧
    sympForm (J u) (J v) = sympForm u v ∧
    sympForm (pairScale r u) v = r * sympForm u v ∧
    sympForm (pairAdd u w) v = sympForm u v + sympForm w v ∧
    sympForm ((1 : R), 0) (0, 1) = 1 := by
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  rcases w with ⟨w0, w1⟩
  simp only [sympForm, pairDot, pairScale, pairAdd, J]
  grind

/-! ## 3. Implicit Perpendicularity, Forced Complex Multiplication & Loop Counting -/

def countCoord {R : Type} (v : Pair R) : R := v.1

theorem orthogonal_motion_leaves_count_unchanged {R : Type} [CommRing R] (x y : R) :
    countCoord (pairAdd (x, 0) (0, y)) = countCoord (x, 0) := by
  simp only [countCoord, pairAdd]; grind

theorem pythagorean_diagonal {R : Type} [CommRing R] (a b : R) :
    pairNormSq (a, b) = pairNormSq (a, 0) + pairNormSq (0, b) := by
  simp only [pairNormSq, pairDot]; grind

/-- Standard complex multiplication on `Pair R`. -/
def complexMul {R : Type} [CommRing R] (u v : Pair R) : Pair R :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- **Uniqueness of the first algebra:** Any bilinear product on `Pair R` with
    unit `(1, 0)` and perpendicular generator `(0, 1)² = (-1, 0)` is uniquely
    forced to be complex multiplication. -/
theorem quarter_turn_forces_complex_mul {R : Type} [CommRing R]
    (mul : Pair R → Pair R → Pair R)
    (hBilin : ∀ a b c d : R,
      mul (a, b) (c, d) =
        pairAdd
          (pairAdd (pairScale (a * c) (mul (1, 0) (1, 0)))
                   (pairScale (a * d) (mul (1, 0) (0, 1))))
          (pairAdd (pairScale (b * c) (mul (0, 1) (1, 0)))
                   (pairScale (b * d) (mul (0, 1) (0, 1)))))
    (hOneL : ∀ v, mul (1, 0) v = v)
    (hOneR : ∀ v, mul v (1, 0) = v)
    (hISq : mul (0, 1) (0, 1) = (-1, 0))
    (u v : Pair R) :
    mul u v = complexMul u v := by
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  rw [hBilin a b c d, hOneL (1, 0), hOneL (0, 1), hOneR (0, 1), hISq]
  simp only [pairAdd, pairScale, complexMul, Prod.mk.injEq]; grind

/-- Complex multiplication preserves squared norm exactly (Brahmagupta–Fibonacci). -/
theorem brahmagupta_fibonacci {R : Type} [CommRing R] (u v : Pair R) :
    pairNormSq (complexMul u v) = pairNormSq u * pairNormSq v := by
  simp only [pairNormSq, pairDot, complexMul]; grind

/-- Exact rational parametrization of the closed unit circle `S¹` without trigonometry. -/
theorem stereographic_unit_circle {R : Type} [CommRing R] (t : R) :
    pairNormSq (1 - t * t, 2 * t) = (1 + t * t) * (1 + t * t) := by
  simp only [pairNormSq, pairDot]; grind

/-- `n`-fold iteration of a closed loop step. -/
def iterLoop {α : Type} : Nat → (α → α) → α → α
  | 0,     _, x => x
  | n + 1, f, x => f (iterLoop n f x)

/-- Addition is sequential concatenation of closed loops. -/
theorem iterLoop_add {α : Type} (m n : Nat) (f : α → α) (x : α) :
    iterLoop (m + n) f x = iterLoop m f (iterLoop n f x) := by
  induction m with
  | zero => simp [iterLoop]
  | succ k ih =>
      have h : k + 1 + n = (k + n) + 1 := by omega
      rw [h, iterLoop, ih, iterLoop]

/-- Multiplication is nested loop scaling (`m` laps of an `n`-cycle). -/
theorem iterLoop_mul {α : Type} (m n : Nat) (f : α → α) (x : α) :
    iterLoop (m * n) f x = iterLoop m (iterLoop n f) x := by
  induction m with
  | zero => simp [iterLoop]
  | succ k ih =>
      have h : (k + 1) * n = n + k * n := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h, iterLoop_add, ih, iterLoop]

/-- Every natural number `n` is an exact completed return count of the quarter-turn loop (`J^{4n} = id`). -/
theorem quarterTurn_completed_laps {R : Type} [CommRing R] (n : Nat) (x : Pair R) :
    iterLoop (4 * n) (J (R := R)) x = x := by
  rw [Nat.mul_comm, iterLoop_mul]
  induction n with
  | zero => rfl
  | succ k ih =>
      change J (J (J (J (iterLoop k (iterLoop 4 (J (R := R))) x)))) = x
      rw [ih, J_fourth_id]

/-- **Bridge from Layer 1 (`RelationalLaws.iterateRef`):**
    The quarter-turn loop `iterLoop n J` is literally an instance of Law 2's
    relational state update `R_{t+1} = F(R_t, X_t)` applied `n` times. -/
theorem quarterTurn_eq_iterateRef {R : Type} [CommRing R] (n : Nat) (x : Pair R) :
    iterLoop n (J (R := R)) x =
      IdentityGenerator.RelationalLaws.iterateRef (fun r (_ : Unit) => J r) x (List.replicate n ()) := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, IdentityGenerator.RelationalLaws.iterateRef]
      rw [← ih (J x)]
      exact iterLoop_add k 1 (J (R := R)) x

/-! ## 4. Constructive Operational Universality of `J` (Executable Compilers) -/

/-- Encode a bit onto `C₄ ⊂ S¹`: `false ↦ (1, 0) = J⁰`, `true ↦ (0, 1) = J¹`. -/
def bitToJ (b : Bool) : Pair Int :=
  if b then (0, 1) else (1, 0)

theorem bitToJ_unit (b : Bool) : pairNormSq (bitToJ b) = 1 := by
  cases b <;> rfl

/-- Quarter-turn `AND`: compose `J^a · J^b` and check opposition (`Re < 0`). -/
def quarterTurnAnd (a b : Bool) : Bool :=
  decide ((complexMul (bitToJ a) (bitToJ b)).1 < 0)

/-- Quarter-turn `NAND`: compose `J^a · J^b` and check non-opposition (`0 ≤ Re`). -/
def quarterTurnNand (a b : Bool) : Bool :=
  decide (0 ≤ (complexMul (bitToJ a) (bitToJ b)).1)

theorem quarterTurn_implements_and (a b : Bool) :
    quarterTurnAnd a b = (a && b) := by
  cases a <;> cases b <;> rfl

theorem quarterTurn_implements_nand (a b : Bool) :
    quarterTurnNand a b = !(a && b) := by
  cases a <;> cases b <;> rfl

/-- Circuits constructed strictly from input reads, a zero reference, and
    the single quarter-turn opposition gate `quarterTurnNand`. -/
inductive JCircuit (n : Nat) : Type where
  | zero  : JCircuit n
  | var   : Fin n → JCircuit n
  | jNand : JCircuit n → JCircuit n → JCircuit n

def JCircuit.eval {n : Nat} : JCircuit n → (Fin n → Bool) → Bool
  | .zero,        _ => false
  | .var i,       x => x i
  | .jNand c₁ c₂, x => quarterTurnNand (c₁.eval x) (c₂.eval x)

def JCircuit.jNot {n : Nat} (c : JCircuit n) : JCircuit n := .jNand c c
def JCircuit.jAnd {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n := JCircuit.jNot (.jNand c₁ c₂)
def JCircuit.jOr  {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n := .jNand (JCircuit.jNot c₁) (JCircuit.jNot c₂)
def JCircuit.jMux {n : Nat} (sel cT cF : JCircuit n) : JCircuit n :=
  JCircuit.jOr (JCircuit.jAnd sel cT) (JCircuit.jAnd (JCircuit.jNot sel) cF)

theorem JCircuit.eval_jNot {n : Nat} (c : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jNot c).eval x = !(c.eval x) := by
  simp only [jNot, eval, quarterTurn_implements_nand]; cases c.eval x <;> rfl

theorem JCircuit.eval_jAnd {n : Nat} (c₁ c₂ : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jAnd c₁ c₂).eval x = (c₁.eval x && c₂.eval x) := by
  simp only [jAnd, eval_jNot, eval, quarterTurn_implements_nand]
  cases c₁.eval x <;> cases c₂.eval x <;> rfl

theorem JCircuit.eval_jOr {n : Nat} (c₁ c₂ : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jOr c₁ c₂).eval x = (c₁.eval x || c₂.eval x) := by
  simp only [jOr, eval, eval_jNot, quarterTurn_implements_nand]
  cases c₁.eval x <;> cases c₂.eval x <;> rfl

theorem JCircuit.eval_jMux {n : Nat} (sel cT cF : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jMux sel cT cF).eval x = if sel.eval x then cT.eval x else cF.eval x := by
  simp only [jMux, eval_jOr, eval_jAnd, eval_jNot]
  cases sel.eval x <;> cases cT.eval x <;> cases cF.eval x <;> rfl

def JCircuit.lift {n : Nat} : JCircuit n → JCircuit (n + 1)
  | .zero        => .zero
  | .var i       => .var ⟨i.val + 1, by omega⟩
  | .jNand c₁ c₂ => .jNand c₁.lift c₂.lift

def tailInput {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, by omega⟩

def consInput {n : Nat} (b : Bool) (xs : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => if h : i.val = 0 then b else xs ⟨i.val - 1, by omega⟩

theorem JCircuit.eval_lift {n : Nat} (c : JCircuit n) (x : Fin (n + 1) → Bool) :
    c.lift.eval x = c.eval (tailInput x) := by
  induction c with
  | zero => rfl
  | var i => rfl
  | jNand c₁ c₂ ih₁ ih₂ => simp only [lift, eval, ih₁, ih₂]

theorem consInput_head_tail {n : Nat} (x : Fin (n + 1) → Bool) :
    consInput (x ⟨0, by omega⟩) (tailInput x) = x := by
  funext ⟨k, hk⟩
  simp only [consInput, tailInput]
  split
  · next h => subst h; rfl
  · next h =>
      have hk' : k - 1 + 1 = k := by omega
      congr 1; exact Fin.ext hk'

/-- **Constructive Compiler `compileBool` (Executable):**
    Directly synthesizes a `JCircuit n` for ANY finite Boolean function `f : (Fin n → Bool) → Bool`. -/
def compileBool : (n : Nat) → ((Fin n → Bool) → Bool) → JCircuit n
  | 0, f => if f (fun i => Fin.elim0 i) then JCircuit.jNot .zero else .zero
  | n + 1, f =>
      let cT := compileBool n (fun xs => f (consInput true xs))
      let cF := compileBool n (fun xs => f (consInput false xs))
      JCircuit.jMux (.var ⟨0, by omega⟩) cT.lift cF.lift

theorem compileBool_correct :
    (n : Nat) → (f : (Fin n → Bool) → Bool) → (x : Fin n → Bool) →
      (compileBool n f).eval x = f x
  | 0, f, x => by
      have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      subst hx
      simp only [compileBool]
      cases hf : f (fun i => Fin.elim0 i) with
      | false => rfl
      | true  => simp [JCircuit.eval_jNot, JCircuit.eval]
  | n + 1, f, x => by
      simp only [compileBool, JCircuit.eval_jMux, JCircuit.eval, JCircuit.eval_lift,
                 compileBool_correct]
      cases hx0 : x ⟨0, by omega⟩ with
      | true =>
          have h := consInput_head_tail x
          rw [hx0] at h
          simp [h]
      | false =>
          have h := consInput_head_tail x
          rw [hx0] at h
          simp [h]

/-- **Constructive Multi-Output Compiler (Executable):**
    Compiles ANY multi-bit function `F : (Fin n → Bool) → (Fin m → Bool)` into `J`-circuits. -/
def compileMulti (n m : Nat) (F : (Fin n → Bool) → (Fin m → Bool)) : Fin m → JCircuit n :=
  fun j => compileBool n (fun x => F x j)

theorem compileMulti_correct (n m : Nat) (F : (Fin n → Bool) → (Fin m → Bool))
    (x : Fin n → Bool) (j : Fin m) :
    (compileMulti n m F j).eval x = F x j :=
  compileBool_correct n (fun y => F y j) x

/-- **Constructive Turing Machine Step Compiler (Executable):**
    Compiles ANY finite-state / Turing machine transition table
    `(state, symbol) ↦ (next_state, written_symbol, head_move)` directly into pure `J`-circuits. -/
def compileTuringStep (sBits symBits : Nat)
    (delta : (Fin sBits → Bool) → (Fin symBits → Bool) →
             (Fin sBits → Bool) × (Fin symBits → Bool) × Bool) :
    (Fin sBits → JCircuit (sBits + symBits)) ×
    (Fin symBits → JCircuit (sBits + symBits)) ×
    JCircuit (sBits + symBits) :=
  let splitIn (x : Fin (sBits + symBits) → Bool) :
      (Fin sBits → Bool) × (Fin symBits → Bool) :=
    (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨sBits + j.val, by omega⟩)
  (compileMulti (sBits + symBits) sBits   (fun x => (delta (splitIn x).1 (splitIn x).2).1),
   compileMulti (sBits + symBits) symBits (fun x => (delta (splitIn x).1 (splitIn x).2).2.1),
   compileBool  (sBits + symBits)         (fun x => (delta (splitIn x).1 (splitIn x).2).2.2))

theorem compileTuringStep_correct (sBits symBits : Nat)
    (delta : (Fin sBits → Bool) → (Fin symBits → Bool) →
             (Fin sBits → Bool) × (Fin symBits → Bool) × Bool)
    (x : Fin (sBits + symBits) → Bool) :
    let splitIn : (Fin sBits → Bool) × (Fin symBits → Bool) :=
      (fun i => x ⟨i.val, by omega⟩, fun j => x ⟨sBits + j.val, by omega⟩)
    let compiled := compileTuringStep sBits symBits delta
    let (st', sy', mv) := delta splitIn.1 splitIn.2
    (∀ i : Fin sBits,   (compiled.1 i).eval x = st' i) ∧
    (∀ j : Fin symBits, (compiled.2.1 j).eval x = sy' j) ∧
    compiled.2.2.eval x = mv :=
  ⟨fun i => compileMulti_correct _ _ _ x i,
   fun j => compileMulti_correct _ _ _ x j,
   compileBool_correct _ _ x⟩

end IdentityGenerator.QuarterTurn
