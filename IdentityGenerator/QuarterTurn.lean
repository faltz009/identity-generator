/-!
# Layer 2 — The Quarter-Turn Generator and Implicit Perpendicularity

Inserting the logic of identity (sameness, difference, and return) into
geometry produces a single minimal operator on pairs `Pair R := R × R`:
the quarter-turn `J (a, b) = (-b, a)`.

Working over any commutative ring `R` (`Lean.Grind.CommRing R` — so every
theorem holds identically over `Int`, `Rat`, `Real`, polynomials, etc.):

- `J` is strictly orthogonal (`dot v (J v) = 0`), norm-preserving
  (`normSq (J v) = normSq v`), returns to exact opposition in two steps
  (`J² = -I`), and closes the loop in four steps (`J⁴ = I`).
- Counting along a 1D line (`(x, 0)`) has perpendicularity built in implicitly:
  orthogonal displacement leaves the count coordinate unchanged, and the unit
  square diagonal satisfies `normSq (1, 1) = 2`.
- Requiring a unit `(1, 0)` and a quarter-turn generator `(0, 1)² = (-1, 0)`
  uniquely forces complex multiplication `(ac - bd, ad + bc)` and exact
  Brahmagupta–Fibonacci norm preservation.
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

/-! ## 1. The Four Fundamental Laws of `J` -/

/-- Perpendicularity: moving along `J v` has zero projection along `v`. -/
theorem J_orthogonal {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 := by
  simp only [pairDot, J]
  grind

/-- Identity preservation: a quarter-turn preserves squared length. -/
theorem J_preserves_norm {R : Type} [CommRing R] (v : Pair R) :
    pairNormSq (J v) = pairNormSq v := by
  simp only [pairNormSq, pairDot, J]
  grind

/-- Two perpendicular steps produce exact opposition (`J² = -I`, `i² = -1`). -/
theorem J_sq_neg {R : Type} [CommRing R] (v : Pair R) :
    J (J v) = pairNeg v := by
  rcases v with ⟨a, b⟩
  simp only [J, pairNeg]

/-- Four perpendicular steps return identically (`J⁴ = I`, `i⁴ = 1`). -/
theorem J_fourth_id {R : Type} [CommRing R] (v : Pair R) :
    J (J (J (J v))) = v := by
  rcases v with ⟨a, b⟩
  simp only [J, Prod.mk.injEq]
  grind

/-- Distinguishing the three fundamental operations:
    1. Perpendicularity (`v → J v`): inner product `0`
    2. Opposition (`v → -v`): inner product `-‖v‖²`
    3. Return (`v → v`): inner product `+‖v‖²` -/
theorem three_operations_profile {R : Type} [CommRing R] (v : Pair R) :
    pairDot v (J v) = 0 ∧
    pairDot v (pairNeg v) = - pairNormSq v ∧
    pairDot v v = pairNormSq v := by
  simp only [pairNormSq, pairDot, J, pairNeg]
  grind

/-- Over the integers, for any nonzero vector `v`, perpendicularity `J v` is
    strictly distinct from both `v` (return) and `-v` (opposition). -/
theorem perpendicular_distinct_from_return_and_opposite (v : Pair Int)
    (hne : v ≠ (0, 0)) :
    J v ≠ v ∧ J v ≠ pairNeg v := by
  rcases v with ⟨a, b⟩
  simp only [J, pairNeg, ne_eq, Prod.mk.injEq] at *
  omega

/-! ## 2. Counting on a Line and Implicit Perpendicularity -/

/-- Projection onto the 1D counting axis. -/
def countCoord {R : Type} (v : Pair R) : R := v.1

/-- Moving in the perpendicular direction `(0, y)` leaves the count unchanged. -/
theorem orthogonal_motion_leaves_count_unchanged {R : Type} [CommRing R] (x y : R) :
    countCoord (pairAdd (x, 0) (0, y)) = countCoord (x, 0) := by
  simp only [countCoord, pairAdd]
  grind

/-- Pythagorean decomposition of perpendicular axes. -/
theorem pythagorean_diagonal {R : Type} [CommRing R] (a b : R) :
    pairNormSq (a, b) = pairNormSq (a, 0) + pairNormSq (0, b) := by
  simp only [pairNormSq, pairDot]
  grind

/-- The unit square diagonal has squared length `2` (`‖(1,1)‖² = 2`). -/
theorem unit_square_diagonal_sq {R : Type} [CommRing R] :
    pairNormSq ((1 : R), (1 : R)) = (2 : R) := by
  simp only [pairNormSq, pairDot]
  grind

/-! ## 3. Quarter-Turn Uniquely Forces Complex Multiplication -/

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
  simp only [pairAdd, pairScale, complexMul, Prod.mk.injEq]
  grind

/-- Complex multiplication preserves squared norm exactly (Brahmagupta–Fibonacci). -/
theorem brahmagupta_fibonacci {R : Type} [CommRing R] (u v : Pair R) :
    pairNormSq (complexMul u v) = pairNormSq u * pairNormSq v := by
  simp only [pairNormSq, pairDot, complexMul]
  grind

/-- Exact rational parametrization of the unit circle `S¹` without trigonometry:
    `(1 - t²)² + (2t)² = (1 + t²)²`. -/
theorem stereographic_unit_circle {R : Type} [CommRing R] (t : R) :
    pairNormSq (1 - t * t, 2 * t) = (1 + t * t) * (1 + t * t) := by
  simp only [pairNormSq, pairDot]
  grind

end IdentityGenerator.QuarterTurn
