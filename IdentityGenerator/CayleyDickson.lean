import IdentityGenerator.QuarterTurn

/-!
# Layer 3 — Recovering Interaction Order (`4D`) & Context (`8D`) Up to the Hurwitz Ceiling

Layer 2 (`S¹`, `2D`) only recovers identity for **one isolated distinction** — because it
is commutative (`ab = ba`), it erases who acted on whom inside an interaction net.
Asking *"what is the minimum needed to recover identity for ordered interactions (`ab ≠ ba`),
and then for grouped contexts (`(ab)c ≠ a(bc)`), while keeping lengths intact?"* unfolds
the 3-line inductive doubling generator `CD R : Nat → Type` directly from `QuarterTurn`
(`cd1_eq_quarterTurn`):
- `CD R 0 = R` (Reals,       dim 1,  `S⁰`)
- `CD R 1 = C` (Complex,     dim 2,  `S¹` — one closed distinction)
- `CD R 2 = H` (Quaternions, dim 4,  `S³` — ordered interactions, associative)
- `CD R 3 = O` (Octonions,   dim 8,  `S⁷` — grouped contexts, single-reference ceiling)
- `CD R 4 = S` (Sedenions,   dim 16, `S¹⁵` — single reference hits blind spots)
- `CD R 5 = P` (Pathions,    dim 32, `S³¹` — composite multi-reference nets) ...

Every universal identity (conjugate involution, anti-automorphism `conj(xy) = conj(y) conj(x)`,
parallelogram law, subalgebra embedding) is proved by induction for ALL `n : Nat`.
Then we prove the exact sharp Hurwitz dichotomies over `Int` (`n ≤ 3` single-reference
ceiling), Moufang identities at `8D`, and qualitative closure at `16D`.
-/

namespace IdentityGenerator.CayleyDickson

open Lean.Grind

/-! ## 1. The 3-Line Inductive Generator -/

/-- The entire Cayley–Dickson tower generated inductively from a base ring `R`. -/
abbrev CD (R : Type) : Nat → Type
  | 0     => R
  | n + 1 => CD R n × CD R n

/-- Algebraic dimension at level `n`: `1, 2, 4, 8, 16, 32, ...`. -/
def cdDim : Nat → Nat
  | 0     => 1
  | n + 1 => 2 * cdDim n

theorem cdDim_eq_pow (n : Nat) : cdDim n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [cdDim, ih, Nat.pow_succ]
      omega

/-! ## 2. Universal Recursive Operations for All `n : Nat` -/

def cdZero {R : Type} [CommRing R] : {n : Nat} → CD R n
  | 0     => 0
  | _ + 1 => (cdZero, cdZero)

def cdOne {R : Type} [CommRing R] : {n : Nat} → CD R n
  | 0     => 1
  | _ + 1 => (cdOne, cdZero)

def cdNeg {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n
  | 0,     x      => -x
  | _ + 1, (a, b) => (cdNeg a, cdNeg b)

def cdAdd {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x + y
  | _ + 1, (a, b), (c, d) => (cdAdd a c, cdAdd b d)

def cdSub {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x - y
  | _ + 1, (a, b), (c, d) => (cdSub a c, cdSub b d)

def cdScale {R : Type} [CommRing R] (s : R) : {n : Nat} → CD R n → CD R n
  | 0,     x      => s * x
  | _ + 1, (a, b) => (cdScale s a, cdScale s b)

def cdConj {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n
  | 0,     x      => x
  | _ + 1, (a, b) => (cdConj a, cdNeg b)

/-- Standard Cayley–Dickson multiplication (Schafer / Baez / Biss–Dugger–Isaksen):
    `(a, b) * (c, d) = (ac - d̄ b,  da + b c̄)`. -/
def cdMul {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => x * y
  | _ + 1, (a, b), (c, d) =>
      (cdSub (cdMul a c) (cdMul (cdConj d) b),
       cdAdd (cdMul d a) (cdMul b (cdConj c)))

def cdDot {R : Type} [CommRing R] : {n : Nat} → CD R n → CD R n → R
  | 0,     x,      y      => x * y
  | _ + 1, (a, b), (c, d) => cdDot a c + cdDot b d

def cdNormSq {R : Type} [CommRing R] : {n : Nat} → CD R n → R
  | 0,     x      => x * x
  | _ + 1, (a, b) => cdNormSq a + cdNormSq b

def cdRe {R : Type} [CommRing R] : {n : Nat} → CD R n → R
  | 0,     x      => x
  | _ + 1, (a, _) => cdRe a

/-- Canonical subalgebra embedding `CD R n ↪ CD R (n + 1)` via `x ↦ (x, 0)`. -/
def cdEmbed {R : Type} [CommRing R] {n : Nat} (x : CD R n) : CD R (n + 1) :=
  (x, cdZero)

/-- Iterated subalgebra embedding `CD R n ↪ CD R (n + k)`. -/
def cdEmbedUp {R : Type} [CommRing R] {n : Nat} : (k : Nat) → CD R n → CD R (n + k)
  | 0,     x => x
  | k + 1, x => cdEmbed (cdEmbedUp k x)

/-- Purely imaginary predicate: `conj(x) = -x`. -/
def cdIsImag {R : Type} [CommRing R] {n : Nat} (x : CD R n) : Prop :=
  cdConj x = cdNeg x

/-! ## 3. Universal Identities Proved by Induction for All `n : Nat` -/

theorem cdAdd_comm {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdAdd x y = cdAdd y x
  | 0, x, y => by simp only [cdAdd]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdAdd, cdAdd_comm a c, cdAdd_comm b d]

theorem cdAdd_assoc {R : Type} [CommRing R] : {n : Nat} → (x y z : CD R n) →
    cdAdd (cdAdd x y) z = cdAdd x (cdAdd y z)
  | 0, x, y, z => by simp only [cdAdd]; grind
  | _ + 1, (a, b), (c, d), (e, f) => by
      simp only [cdAdd, cdAdd_assoc a c e, cdAdd_assoc b d f]

theorem cdAdd_zero_left {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd cdZero x = x
  | 0, x => by simp only [cdAdd, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdAdd, cdZero, cdAdd_zero_left a, cdAdd_zero_left b]

theorem cdAdd_zero_right {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd x cdZero = x
  | 0, x => by simp only [cdAdd, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdAdd, cdZero, cdAdd_zero_right a, cdAdd_zero_right b]

theorem cdNeg_zero {R : Type} [CommRing R] : {n : Nat} →
    cdNeg (cdZero : CD R n) = cdZero
  | 0 => by simp only [cdNeg, cdZero]; grind
  | _ + 1 => by simp only [cdNeg, cdZero, cdNeg_zero]

theorem cdNeg_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNeg (cdNeg x) = x
  | 0, x => by simp only [cdNeg]; grind
  | _ + 1, (a, b) => by simp only [cdNeg, cdNeg_neg a, cdNeg_neg b]

theorem cdNeg_add {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNeg (cdAdd x y) = cdAdd (cdNeg x) (cdNeg y)
  | 0, x, y => by simp only [cdNeg, cdAdd]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdNeg, cdAdd, cdNeg_add a c, cdNeg_add b d]

theorem cdSub_eq_add_neg {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdSub x y = cdAdd x (cdNeg y)
  | 0, x, y => by simp only [cdSub, cdAdd, cdNeg]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdSub, cdAdd, cdNeg, cdSub_eq_add_neg a c, cdSub_eq_add_neg b d]

theorem cdSub_zero_right {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdSub x cdZero = x
  | 0, x => by simp only [cdSub, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdSub, cdZero, cdSub_zero_right a, cdSub_zero_right b]

theorem cdSub_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdSub x x = cdZero
  | 0, x => by simp only [cdSub, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdSub, cdZero, cdSub_self a, cdSub_self b]

theorem cdAdd_neg_cancel {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdAdd x (cdNeg x) = cdZero
  | 0, x => by simp only [cdAdd, cdNeg, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdAdd, cdNeg, cdZero, cdAdd_neg_cancel a, cdAdd_neg_cancel b]

theorem cdNeg_sub {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNeg (cdSub x y) = cdSub y x
  | 0, x, y => by simp only [cdNeg, cdSub]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdNeg, cdSub, cdNeg_sub a c, cdNeg_sub b d]

theorem cdScale_add_left {R : Type} [CommRing R] (r s : R) : {n : Nat} → (x : CD R n) →
    cdScale (r + s) x = cdAdd (cdScale r x) (cdScale s x)
  | 0, x => by simp only [cdScale, cdAdd]; grind
  | _ + 1, (a, b) => by
      simp only [cdScale, cdAdd, cdScale_add_left r s a, cdScale_add_left r s b]

theorem cdScale_add_right {R : Type} [CommRing R] (s : R) : {n : Nat} → (x y : CD R n) →
    cdScale s (cdAdd x y) = cdAdd (cdScale s x) (cdScale s y)
  | 0, x, y => by simp only [cdScale, cdAdd]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdScale, cdAdd, cdScale_add_right s a c, cdScale_add_right s b d]

theorem cdScale_mul {R : Type} [CommRing R] (r s : R) : {n : Nat} → (x : CD R n) →
    cdScale (r * s) x = cdScale r (cdScale s x)
  | 0, x => by simp only [cdScale]; grind
  | _ + 1, (a, b) => by
      simp only [cdScale, cdScale_mul r s a, cdScale_mul r s b]

theorem cdScale_one {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (1 : R) x = x
  | 0, x => by simp only [cdScale]; grind
  | _ + 1, (a, b) => by
      simp only [cdScale, cdScale_one a, cdScale_one b]

theorem cdScale_zero {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (0 : R) x = cdZero
  | 0, x => by simp only [cdScale, cdZero]; grind
  | _ + 1, (a, b) => by
      simp only [cdScale, cdZero, cdScale_zero a, cdScale_zero b]

theorem cdScale_two {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdScale (2 : R) x = cdAdd x x
  | 0, x => by simp only [cdScale, cdAdd]; grind
  | _ + 1, (a, b) => by
      simp only [cdScale, cdAdd, cdScale_two a, cdScale_two b]

theorem cdConj_zero {R : Type} [CommRing R] : {n : Nat} →
    cdConj (cdZero : CD R n) = cdZero
  | 0 => rfl
  | _ + 1 => by simp only [cdConj, cdZero, cdConj_zero, cdNeg_zero]

theorem cdConj_one {R : Type} [CommRing R] : {n : Nat} →
    cdConj (cdOne : CD R n) = cdOne
  | 0 => rfl
  | _ + 1 => by simp only [cdConj, cdOne, cdConj_one, cdNeg_zero]

theorem cdConj_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdConj (cdNeg x) = cdNeg (cdConj x)
  | 0, x => rfl
  | _ + 1, (a, b) => by simp only [cdConj, cdNeg, cdConj_neg a]

theorem cdConj_add {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdAdd x y) = cdAdd (cdConj x) (cdConj y)
  | 0, _, _ => rfl
  | _ + 1, (a, b), (c, d) => by
      simp only [cdConj, cdAdd, cdConj_add a c, cdNeg_add b d]

theorem cdConj_sub {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdSub x y) = cdSub (cdConj x) (cdConj y)
  | 0, _, _ => rfl
  | _ + 1, (a, b), (c, d) => by
      rw [cdSub_eq_add_neg, cdConj_add, cdConj_neg, cdSub_eq_add_neg]

theorem cdConj_involutive {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdConj (cdConj x) = x
  | 0, _ => rfl
  | _ + 1, (a, b) => by
      simp only [cdConj, cdConj_involutive a, cdNeg_neg b]

theorem cdMul_zero_both {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul cdZero x = cdZero ∧ cdMul x cdZero = cdZero
  | 0, x => by simp only [cdMul, cdZero]; grind
  | _ + 1, (a, b) => by
      have ha := cdMul_zero_both a
      have hb := cdMul_zero_both b
      have hcb := cdMul_zero_both (cdConj b)
      have hca := cdMul_zero_both (cdConj a)
      simp only [cdMul, cdZero, cdConj_zero, ha.1, ha.2, hb.1, hb.2, hcb.2, hca.1,
                 cdSub_self, cdAdd_zero_left, and_self]

theorem cdMul_zero_left {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul cdZero x = cdZero := (cdMul_zero_both x).1

theorem cdMul_zero_right {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul x cdZero = cdZero := (cdMul_zero_both x).2

theorem cdMul_one_both {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul cdOne x = x ∧ cdMul x cdOne = x
  | 0, x => by simp only [cdMul, cdOne]; grind
  | _ + 1, (a, b) => by
      have ha := cdMul_one_both a
      have hb := cdMul_one_both b
      simp only [cdMul, cdOne, cdConj_zero, cdConj_one,
                 cdMul_zero_left, cdMul_zero_right,
                 ha.1, ha.2, hb.2,
                 cdSub_zero_right, cdAdd_zero_left, cdAdd_zero_right, and_self]

theorem cdMul_one_left {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul cdOne x = x := (cdMul_one_both x).1

theorem cdMul_one_right {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdMul x cdOne = x := (cdMul_one_both x).2

theorem cdMul_neg_both {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdMul (cdNeg x) y = cdNeg (cdMul x y) ∧ cdMul x (cdNeg y) = cdNeg (cdMul x y)
  | 0, x, y => by simp only [cdMul, cdNeg]; grind
  | _ + 1, (a, b), (c, d) => by
      have hac := cdMul_neg_both a c
      have hdb := cdMul_neg_both (cdConj d) b
      have hda := cdMul_neg_both d a
      have hbc := cdMul_neg_both b (cdConj c)
      simp only [cdMul, cdNeg, cdConj_neg,
                 hac.1, hac.2, hdb.1, hdb.2, hda.1, hda.2, hbc.1, hbc.2,
                 cdSub_eq_add_neg, cdNeg_add, cdNeg_neg, and_self]

theorem cdMul_neg_left {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdMul (cdNeg x) y = cdNeg (cdMul x y) := (cdMul_neg_both x y).1

theorem cdMul_neg_right {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdMul x (cdNeg y) = cdNeg (cdMul x y) := (cdMul_neg_both x y).2

theorem cdAdd_four_swap {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd a b) (cdAdd c d) = cdAdd (cdAdd a c) (cdAdd b d) := by
  rw [cdAdd_assoc, ← cdAdd_assoc b c d, cdAdd_comm b c, cdAdd_assoc c b d, ← cdAdd_assoc]

theorem cdMul_add_both {R : Type} [CommRing R] : {n : Nat} →
    (∀ x y z : CD R n, cdMul (cdAdd x y) z = cdAdd (cdMul x z) (cdMul y z)) ∧
    (∀ x y z : CD R n, cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z))
  | 0 => ⟨fun x y z => by simp only [cdMul, cdAdd]; grind,
          fun x y z => by simp only [cdMul, cdAdd]; grind⟩
  | m + 1 => by
      have ih := cdMul_add_both (R := R) (n := m)
      have ihL := ih.1
      have ihR := ih.2
      constructor
      · intro (a1, b1) (a2, b2) (c, d)
        simp only [cdMul, cdAdd, ihL, ihR, cdSub_eq_add_neg, cdNeg_add, Prod.mk.injEq]
        exact ⟨cdAdd_four_swap _ _ _ _, cdAdd_four_swap _ _ _ _⟩
      · intro (a, b) (c1, d1) (c2, d2)
        simp only [cdMul, cdAdd, cdConj_add, ihL, ihR, cdSub_eq_add_neg, cdNeg_add, Prod.mk.injEq]
        exact ⟨cdAdd_four_swap _ _ _ _, cdAdd_four_swap _ _ _ _⟩

theorem cdMul_add_left {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul (cdAdd x y) z = cdAdd (cdMul x z) (cdMul y z) := cdMul_add_both.1 x y z

theorem cdMul_add_right {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z) := cdMul_add_both.2 x y z

theorem cdScale_neg {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdScale s (cdNeg x) = cdNeg (cdScale s x)
  | 0, x => by simp only [cdScale, cdNeg]; grind
  | _ + 1, (a, b) => by simp only [cdScale, cdNeg, cdScale_neg s a, cdScale_neg s b]

theorem cdConj_scale {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdConj (cdScale s x) = cdScale s (cdConj x)
  | 0, _ => rfl
  | _ + 1, (a, b) => by
      simp only [cdConj, cdScale, cdConj_scale s a, cdScale_neg s b]

theorem cdMul_scale_both {R : Type} [CommRing R] (s : R) : {n : Nat} → (x y : CD R n) →
    cdMul (cdScale s x) y = cdScale s (cdMul x y) ∧
    cdMul x (cdScale s y) = cdScale s (cdMul x y)
  | 0, x, y => by simp only [cdMul, cdScale]; grind
  | _ + 1, (a, b), (c, d) => by
      have hac := cdMul_scale_both s a c
      have hdb := cdMul_scale_both s (cdConj d) b
      have hda := cdMul_scale_both s d a
      have hbc := cdMul_scale_both s b (cdConj c)
      simp only [cdMul, cdScale, cdConj_scale, hac.1, hac.2, hdb.1, hdb.2,
                 hda.1, hda.2, hbc.1, hbc.2,
                 cdSub_eq_add_neg, cdScale_add_right, cdScale_neg, and_self]

theorem cdMul_scale_left {R : Type} [CommRing R] {n : Nat} (s : R) (x y : CD R n) :
    cdMul (cdScale s x) y = cdScale s (cdMul x y) := (cdMul_scale_both s x y).1

theorem cdMul_scale_right {R : Type} [CommRing R] {n : Nat} (s : R) (x y : CD R n) :
    cdMul x (cdScale s y) = cdScale s (cdMul x y) := (cdMul_scale_both s x y).2

theorem cdMul_sub_left {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul (cdSub x y) z = cdSub (cdMul x z) (cdMul y z) := by
  rw [cdSub_eq_add_neg, cdMul_add_left, cdMul_neg_left, ← cdSub_eq_add_neg]

theorem cdMul_sub_right {R : Type} [CommRing R] {n : Nat} (x y z : CD R n) :
    cdMul x (cdSub y z) = cdSub (cdMul x y) (cdMul x z) := by
  rw [cdSub_eq_add_neg, cdMul_add_right, cdMul_neg_right, ← cdSub_eq_add_neg]

/-- Conjugation is an exact anti-automorphism `conj(xy) = conj(y) conj(x)`
    at EVERY level `n : Nat` of the Cayley–Dickson tower. -/
theorem cdConj_mul {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdConj (cdMul x y) = cdMul (cdConj y) (cdConj x)
  | 0, x, y => by simp only [cdConj, cdMul]; grind
  | _ + 1, (a, b), (c, d) => by
      have ih1 := cdConj_mul a c
      have ih2 := cdConj_mul (cdConj d) b
      simp only [cdConj, cdMul, Prod.mk.injEq]
      constructor
      · rw [cdConj_sub, ih1, ih2, cdConj_involutive, cdConj_neg,
            cdMul_neg_left, cdMul_neg_right, cdSub_eq_add_neg, cdSub_eq_add_neg,
            cdNeg_neg]
      · rw [cdNeg_add, cdMul_neg_left, cdMul_neg_left, cdConj_involutive, cdAdd_comm]

theorem cdNormSq_zero {R : Type} [CommRing R] : {n : Nat} →
    cdNormSq (cdZero : CD R n) = 0
  | 0 => by simp only [cdNormSq, cdZero]; grind
  | _ + 1 => by simp only [cdNormSq, cdZero, cdNormSq_zero]; grind

theorem cdNormSq_one {R : Type} [CommRing R] : {n : Nat} →
    cdNormSq (cdOne : CD R n) = 1
  | 0 => by simp only [cdNormSq, cdOne]; grind
  | _ + 1 => by simp only [cdNormSq, cdOne, cdNormSq_one, cdNormSq_zero]; grind

theorem cdNormSq_neg {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNormSq (cdNeg x) = cdNormSq x
  | 0, x => by simp only [cdNormSq, cdNeg]; grind
  | _ + 1, (a, b) => by simp only [cdNormSq, cdNeg, cdNormSq_neg a, cdNormSq_neg b]

theorem cdNormSq_conj {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdNormSq (cdConj x) = cdNormSq x
  | 0, _ => rfl
  | _ + 1, (a, b) => by
      simp only [cdNormSq, cdConj, cdNormSq_conj a, cdNormSq_neg b]

theorem cdNormSq_scale {R : Type} [CommRing R] (s : R) : {n : Nat} → (x : CD R n) →
    cdNormSq (cdScale s x) = (s * s) * cdNormSq x
  | 0, x => by simp only [cdNormSq, cdScale]; grind
  | _ + 1, (a, b) => by
      simp only [cdNormSq, cdScale, cdNormSq_scale s a, cdNormSq_scale s b]
      grind

/-- Universal `S¹` loop closure (`x · x̄ = x̄ · x = ‖x‖² · 1`) across EVERY level `n : Nat`
    of the Cayley–Dickson tower. Every nonzero element in every `CD_n` (`1D, 2D, 4D, 8D, 16D, 32D, ...`)
    retains an exact two-sided inverse `x̄ / ‖x‖²` — separating `CD_n` from higher Clifford algebras
    `Cl(0, n ≥ 3)` and matrix algebras `M_k(ℝ)` (`k ≥ 2`), where nonzero elements lose invertibility. -/
theorem cd_mul_conj_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdMul x (cdConj x) = cdScale (cdNormSq x) cdOne ∧
    cdMul (cdConj x) x = cdScale (cdNormSq x) cdOne
  | 0, x => by simp only [cdMul, cdConj, cdScale, cdNormSq, cdOne]; grind
  | _ + 1, (a, b) => by
      have ha := cd_mul_conj_self a
      have hb := cd_mul_conj_self b
      have hsz : ∀ {m : Nat} (s : R), cdScale s (cdZero : CD R m) = cdZero := by
        intro m s
        induction m with
        | zero => simp only [cdScale, cdZero]; grind
        | succ m ih => simp only [cdScale, cdZero, ih]
      constructor
      · simp only [cdMul, cdConj, cdScale, cdNormSq, cdOne, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [ha.1, cdConj_neg, cdMul_neg_left, cdSub_eq_add_neg, cdNeg_neg, hb.2,
              ← cdScale_add_left]
        · rw [cdMul_neg_left, cdConj_involutive, cdAdd_comm, cdAdd_neg_cancel, hsz]
      · simp only [cdMul, cdConj, cdScale, cdNormSq, cdOne, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [ha.2, cdMul_neg_right, cdSub_eq_add_neg, cdNeg_neg, hb.2, ← cdScale_add_left]
        · rw [cdMul_neg_left, cdAdd_neg_cancel, hsz]

theorem cdDot_comm {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdDot x y = cdDot y x
  | 0, x, y => by simp only [cdDot]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdDot, cdDot_comm a c, cdDot_comm b d]

theorem cdDot_self {R : Type} [CommRing R] : {n : Nat} → (x : CD R n) →
    cdDot x x = cdNormSq x
  | 0, _ => rfl
  | _ + 1, (a, b) => by simp only [cdDot, cdNormSq, cdDot_self a, cdDot_self b]

/-- Universal parallelogram law across EVERY level `n : Nat` of the tower:
    `‖x + y‖² + ‖x - y‖² = 2‖x‖² + 2‖y‖²`.
    This is the algebraic engine behind exact multi-observer complementarity. -/
theorem cd_parallelogram {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNormSq (cdAdd x y) + cdNormSq (cdSub x y) =
      2 * cdNormSq x + 2 * cdNormSq y
  | 0, x, y => by simp only [cdNormSq, cdAdd, cdSub]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdNormSq, cdAdd, cdSub]
      have h1 := cd_parallelogram a c
      have h2 := cd_parallelogram b d
      grind

/-! ## 4. Subalgebra Embeddings Preserve All Structure -/

theorem cdEmbed_zero {R : Type} [CommRing R] {n : Nat} :
    cdEmbed (cdZero : CD R n) = cdZero := rfl

theorem cdEmbed_mul {R : Type} [CommRing R] {n : Nat} (x y : CD R n) :
    cdEmbed (cdMul x y) = cdMul (cdEmbed x) (cdEmbed y) := by
  simp only [cdEmbed, cdMul, cdConj_zero, cdMul_zero_left, cdMul_zero_right,
             cdSub_zero_right, cdAdd_zero_left]

theorem cdEmbed_normSq {R : Type} [CommRing R] {n : Nat} (x : CD R n) :
    cdNormSq (cdEmbed x) = cdNormSq x := by
  simp only [cdEmbed, cdNormSq, cdNormSq_zero]
  grind

theorem cdEmbed_injective {R : Type} [CommRing R] {n : Nat} {x y : CD R n}
    (h : cdEmbed x = cdEmbed y) : x = y := by
  exact (Prod.mk.inj h).1

theorem cdEmbedUp_zero {R : Type} [CommRing R] {n : Nat} : (k : Nat) →
    cdEmbedUp k (cdZero : CD R n) = cdZero
  | 0 => rfl
  | k + 1 => by simp only [cdEmbedUp, cdEmbedUp_zero k, cdEmbed_zero]

theorem cdEmbedUp_mul {R : Type} [CommRing R] {n : Nat} : (k : Nat) → (x y : CD R n) →
    cdEmbedUp k (cdMul x y) = cdMul (cdEmbedUp k x) (cdEmbedUp k y)
  | 0, _, _ => rfl
  | k + 1, x, y => by simp only [cdEmbedUp, cdEmbedUp_mul k x y, cdEmbed_mul]

theorem cdEmbedUp_normSq {R : Type} [CommRing R] {n : Nat} : (k : Nat) → (x : CD R n) →
    cdNormSq (cdEmbedUp k x) = cdNormSq x
  | 0, _ => rfl
  | k + 1, x => by simp only [cdEmbedUp, cdEmbed_normSq, cdEmbedUp_normSq k x]

theorem cdEmbedUp_injective {R : Type} [CommRing R] {n : Nat} : (k : Nat) →
    {x y : CD R n} → cdEmbedUp k x = cdEmbedUp k y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => cdEmbedUp_injective k (cdEmbed_injective h)

/-- New perpendicular unit `ℓ = (0, 1)` adjoined at level `n + 1`. -/
def cdPerp {R : Type} [CommRing R] {n : Nat} : CD R (n + 1) :=
  (cdZero, cdOne)

/-- Universal triadic axis doubling across EVERY level `n : Nat` of the tower:
    adjoining a single new perpendicular unit `ℓ = (0, 1)` to any purely imaginary
    element `x` (`cdIsImag x`, `cdRe x = 0`) forces their interaction `k = x' · ℓ`
    to equal `(0, x)`, anti-commute (`ℓ · x' = -k`), form a mutually perpendicular
    triad orthogonal to the scalar axis `1` (`x' ⊥ ℓ`, `x' ⊥ k`, `ℓ ⊥ k`, `1 ⊥ k`),
    preserve norm (`‖k‖² = ‖x‖²`), and remain purely imaginary for the next rung. -/
theorem cd_triad_doubling {R : Type} [CommRing R] {n : Nat} (x : CD R n)
    (himag : cdIsImag x) (hre : cdRe x = 0) :
    let x' : CD R (n + 1) := cdEmbed x
    let l  : CD R (n + 1) := cdPerp
    let k  : CD R (n + 1) := cdMul x' l
    k = (cdZero, x) ∧
    cdMul l x' = cdNeg k ∧
    cdDot x' l = 0 ∧
    cdDot x' k = 0 ∧
    cdDot l k = 0 ∧
    cdDot cdOne k = 0 ∧
    cdNormSq k = cdNormSq x ∧
    cdIsImag k ∧
    cdRe k = 0 := by
  have hdot0 : ∀ {m : Nat} (y : CD R m), cdDot y cdZero = 0 := by
    intro m
    induction m with
    | zero => intro y; simp only [cdDot, cdZero]; grind
    | succ m ih =>
        intro (a, b)
        simp only [cdDot, cdZero, ih a, ih b]; grind
  have hdot1 : ∀ {m : Nat} (y : CD R m), cdDot cdOne y = cdRe y := by
    intro m
    induction m with
    | zero => intro y; simp only [cdDot, cdOne, cdRe]; grind
    | succ m ih =>
        intro (a, b)
        simp only [cdDot, cdOne, cdRe, ih a, cdDot_comm cdZero b, hdot0 b]; grind
  have hk : cdMul (cdEmbed x) (cdPerp : CD R (n + 1)) = (cdZero, x) := by
    simp only [cdEmbed, cdPerp, cdMul, cdMul_zero_right, cdMul_zero_left,
               cdMul_one_left, cdSub_zero_right, cdAdd_zero_right]
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    simp only [cdEmbed, cdPerp, cdMul, cdNeg, cdConj_zero, cdMul_zero_left,
               cdMul_zero_right, cdMul_one_left, cdSub_zero_right, cdAdd_zero_left,
               cdNeg_zero]
    rw [himag]
  · simp only [cdEmbed, cdPerp, cdDot, hdot0 x, cdDot_comm cdZero cdOne, hdot0 cdOne]
    grind
  · rw [hk]
    simp only [cdEmbed, cdDot, hdot0 x, cdDot_comm cdZero x]
    grind
  · rw [hk]
    simp only [cdPerp, cdDot, hdot0 cdZero, hdot1 x, hre]
    grind
  · rw [hk]
    simp only [cdOne, cdDot, hdot0 cdOne, cdDot_comm cdZero x, hdot0 x]
    grind
  · rw [hk]
    simp only [cdNormSq, cdNormSq_zero]
    grind
  · rw [hk]
    simp only [cdIsImag, cdConj, cdNeg, cdConj_zero, cdNeg_zero]
  · rw [hk]
    have hre0 : ∀ {m : Nat}, cdRe (cdZero : CD R m) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => exact ih
    simp only [cdRe, hre0]

/-- Imaginary-axis triadic recurrence across every level of the tower:
    `old axes + one new perpendicular + their interaction = (2^n - 1) + 1 + (2^n - 1)`
    (`1 + 1 + 1 = 3` at `S³`, `3 + 1 + 3 = 7` at `S⁷`, `7 + 1 + 7 = 15` at `S¹⁵`). -/
theorem cdImagDim_triad_recurrence (n : Nat) :
    cdDim (n + 1) - 1 = (cdDim n - 1) + 1 + (cdDim n - 1) := by
  have hpos : 1 ≤ cdDim n := by
    rw [cdDim_eq_pow]
    exact Nat.one_le_pow n 2 (by decide)
  simp only [cdDim]
  omega

/-- Minimal axioms of any unital norm-preserving composition algebra `A` over `R`
    (satisfied by every normed division algebra `ℝ, ℂ, ℍ, 𝕆`). -/
structure CompositionAlg (R : Type) [CommRing R] (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  smul : R → A → A
  mul  : A → A → A
  conj : A → A
  dot  : A → A → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_zero : ∀ x, smul 0 x = zero
  smul_one : ∀ x, smul 1 x = x
  smul_add_left : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_one_left : ∀ x, mul one x = x
  mul_one_right : ∀ x, mul x one = x
  mul_add_left : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_neg_left : ∀ x y, mul (neg x) y = neg (mul x y)
  mul_neg_right : ∀ x y, mul x (neg y) = neg (mul x y)
  conj_add : ∀ x y, conj (add x y) = add (conj x) (conj y)
  conj_neg : ∀ x, conj (neg x) = neg (conj x)
  conj_invol : ∀ x, conj (conj x) = x
  conj_mul : ∀ x y, conj (mul x y) = mul (conj y) (conj x)
  dot_comm : ∀ x y, dot x y = dot y x
  dot_add_left : ∀ x y z, dot (add x y) z = dot x z + dot y z
  dot_mul_left : ∀ x y z, dot (mul x y) z = dot y (mul (conj x) z)
  mul_conj_left : ∀ x z, mul x (mul (conj x) z) = smul (dot x x) z
  mul_conj_right : ∀ z x, mul (mul z (conj x)) x = smul (dot x x) z

/-- **Hurwitz–Albert Uniqueness of Cayley–Dickson Doubling:**
    In ANY unital norm-preserving composition algebra `A` over `R`, if `B ⊆ A` is a
    subalgebra (containing `one`, closed under `mul` and `conj`) and `l ∈ A` is ANY
    unit element perpendicular to `B` (`dot l l = 1`, `∀ x ∈ B, dot x l = 0`), then
    multiplication on `B ⊕ B·l` is UNIQUELY FORCED to be the exact Cayley–Dickson rule:
    `(a + b·l)(c + d·l) = (a·c - d̄·b) + (d·a + b·c̄)·l`. -/
theorem hurwitz_albert_doubling_unique {R : Type} [CommRing R] {A : Type}
    (C : CompositionAlg R A) (B : A → Prop)
    (hB_one : B C.one)
    (hB_mul : ∀ {x y}, B x → B y → B (C.mul x y))
    (hB_conj : ∀ {x}, B x → B (C.conj x))
    (l : A) (hl_unit : C.dot l l = 1) (hl_perp : ∀ {x}, B x → C.dot x l = 0)
    (a b c d : A) (ha : B a) (hb : B b) (hc : B c) (hd : B d) :
    C.mul (C.add a (C.mul b l)) (C.add c (C.mul d l)) =
      C.add (C.add (C.mul a c) (C.neg (C.mul (C.conj d) b)))
            (C.mul (C.add (C.mul d a) (C.mul b (C.conj c))) l) := by
  have hadd_zero_left : ∀ x, C.add C.zero x = x := fun x => by
    rw [C.add_comm, C.add_zero]
  have hadd_cancel : ∀ x y z, C.add x y = C.add x z → y = z := fun x y z h => by
    have h1 := congrArg (C.add (C.neg x)) h
    rw [← C.add_assoc, ← C.add_assoc, C.add_comm (C.neg x) x, C.add_neg,
        hadd_zero_left, hadd_zero_left] at h1
    exact h1
  have hneg_unique : ∀ x y, C.add x y = C.zero → x = C.neg y := fun x y h => by
    have h1 : C.add y x = C.add y (C.neg y) := by rw [C.add_comm, h, C.add_neg]
    exact hadd_cancel y x (C.neg y) h1
  have hneg_neg : ∀ x, C.neg (C.neg x) = x := fun x => by
    symm; exact hneg_unique x (C.neg x) (C.add_neg x)
  have hdot_add_right : ∀ x y z, C.dot x (C.add y z) = C.dot x y + C.dot x z := fun x y z => by
    rw [C.dot_comm, C.dot_add_left, C.dot_comm y x, C.dot_comm z x]
  have hpol_left : ∀ x y z,
      C.add (C.mul x (C.mul (C.conj y) z)) (C.mul y (C.mul (C.conj x) z)) =
        C.smul (2 * C.dot x y) z := by
    intro x y z
    have h := C.mul_conj_left (C.add x y) z
    rw [C.conj_add, C.mul_add_left, C.mul_add_left,
        C.mul_add_right, C.mul_add_right,
        C.mul_conj_left x z, C.mul_conj_left y z,
        C.dot_add_left, hdot_add_right, hdot_add_right, C.dot_comm y x] at h
    have h2 : C.dot x x + C.dot x y + (C.dot x y + C.dot y y) =
        C.dot x x + (2 * C.dot x y + C.dot y y) := by grind
    rw [h2, C.smul_add_left, C.smul_add_left] at h
    have hrearr :
        C.add (C.add (C.smul (C.dot x x) z) (C.mul x (C.mul (C.conj y) z)))
              (C.add (C.mul y (C.mul (C.conj x) z)) (C.smul (C.dot y y) z)) =
        C.add (C.smul (C.dot x x) z)
              (C.add (C.add (C.mul x (C.mul (C.conj y) z)) (C.mul y (C.mul (C.conj x) z)))
                     (C.smul (C.dot y y) z)) := by
      rw [C.add_assoc, ← C.add_assoc (C.mul x (C.mul (C.conj y) z))]
    rw [hrearr] at h
    have h' := hadd_cancel (C.smul (C.dot x x) z) _ _ h
    rw [C.add_comm _ (C.smul (C.dot y y) z), C.add_comm (C.smul (2 * C.dot x y) z)] at h'
    exact hadd_cancel (C.smul (C.dot y y) z) _ _ h'
  have hpol_right : ∀ z x y,
      C.add (C.mul (C.mul z (C.conj y)) x) (C.mul (C.mul z (C.conj x)) y) =
        C.smul (2 * C.dot x y) z := by
    intro z x y
    have h := C.mul_conj_right z (C.add x y)
    rw [C.conj_add, C.mul_add_right, C.mul_add_right, C.mul_add_left, C.mul_add_left,
        C.mul_conj_right z x, C.mul_conj_right z y,
        C.dot_add_left, hdot_add_right, hdot_add_right, C.dot_comm y x] at h
    have h2 : C.dot x x + C.dot x y + (C.dot x y + C.dot y y) =
        C.dot x x + (2 * C.dot x y + C.dot y y) := by grind
    rw [h2, C.smul_add_left, C.smul_add_left] at h
    have hrearr :
        C.add (C.add (C.smul (C.dot x x) z) (C.mul (C.mul z (C.conj y)) x))
              (C.add (C.mul (C.mul z (C.conj x)) y) (C.smul (C.dot y y) z)) =
        C.add (C.smul (C.dot x x) z)
              (C.add (C.add (C.mul (C.mul z (C.conj y)) x) (C.mul (C.mul z (C.conj x)) y))
                     (C.smul (C.dot y y) z)) := by
      rw [C.add_assoc, ← C.add_assoc (C.mul (C.mul z (C.conj y)) x)]
    rw [hrearr] at h
    have h' := hadd_cancel (C.smul (C.dot x x) z) _ _ h
    rw [C.add_comm _ (C.smul (C.dot y y) z), C.add_comm (C.smul (2 * C.dot x y) z)] at h'
    exact hadd_cancel (C.smul (C.dot y y) z) _ _ h'
  have hconj_one : C.conj C.one = C.one := by
    have h := C.conj_mul C.one (C.conj C.one)
    rw [C.mul_one_left, C.conj_invol, C.mul_one_left] at h
    exact h.symm
  have hconj_l : C.conj l = C.neg l := by
    have h := hpol_left C.one l C.one
    rw [C.mul_one_left, C.mul_one_right, hconj_one, C.mul_one_left, C.mul_one_right,
        hl_perp hB_one] at h
    have h0 : (2 : R) * 0 = 0 := by grind
    rw [h0, C.smul_zero] at h
    exact hneg_unique (C.conj l) l h
  have hswap_l : ∀ {x}, B x → C.mul l x = C.mul (C.conj x) l := by
    intro x hx
    have h := hpol_left (C.conj x) l C.one
    rw [C.mul_one_right, C.mul_one_right, hconj_l, C.conj_invol,
        C.mul_neg_right, hl_perp (hB_conj hx)] at h
    have h0 : (2 : R) * 0 = 0 := by grind
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul l x) (C.neg (C.mul (C.conj x) l)) h
    rw [hneg_neg] at h'
    exact h'
  -- Forced cross term 1: a · (d · l) = (d · a) · l
  have h1 : C.mul a (C.mul d l) = C.mul (C.mul d a) l := by
    have h := hpol_left a l (C.conj d)
    rw [hconj_l, C.mul_neg_left, C.mul_neg_right, hl_perp ha] at h
    have h0 : (2 : R) * 0 = 0 := by grind
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul l (C.mul (C.conj a) (C.conj d)))
                           (C.neg (C.mul a (C.mul l (C.conj d)))) h
    rw [hneg_neg, hswap_l (hB_conj hd), C.conj_invol,
        hswap_l (hB_mul (hB_conj ha) (hB_conj hd)),
        C.conj_mul, C.conj_invol, C.conj_invol] at h'
    exact h'.symm
  -- Forced cross term 2: (b · l) · c = (b · c̄) · l
  have h2 : C.mul (C.mul b l) c = C.mul (C.mul b (C.conj c)) l := by
    have h := hpol_right b c l
    rw [hconj_l, C.mul_neg_right, C.mul_neg_left, hl_perp hc] at h
    have h0 : (2 : R) * 0 = 0 := by grind
    rw [h0, C.smul_zero, C.add_comm] at h
    have h' := hneg_unique (C.mul (C.mul b (C.conj c)) l)
                           (C.neg (C.mul (C.mul b l) c)) h
    rw [hneg_neg] at h'
    exact h'.symm
  -- Forced cross term 3: (b · l) · (d · l) = -(d̄ · b)
  have h3 : C.mul (C.mul b l) (C.mul d l) = C.neg (C.mul (C.conj d) b) := by
    have hdot_db : C.dot (C.conj d) (C.mul b l) = 0 := by
      rw [C.dot_comm, C.dot_mul_left, C.dot_comm, hl_perp (hB_mul (hB_conj hb) (hB_conj hd))]
    have hconj_bl : C.conj (C.mul b l) = C.neg (C.mul b l) := by
      rw [C.conj_mul, hconj_l, C.mul_neg_left, hswap_l (hB_conj hb), C.conj_invol]
    have hbl_l : C.mul (C.mul b l) l = C.neg b := by
      have hm := C.mul_conj_right b l
      rw [hconj_l, C.mul_neg_right, C.mul_neg_left, hl_unit, C.smul_one] at hm
      have h' := congrArg C.neg hm
      rw [hneg_neg] at h'
      exact h'
    have h := hpol_left (C.conj d) (C.mul b l) l
    rw [hconj_bl, C.mul_neg_left, C.mul_neg_right, hbl_l, C.mul_neg_right, hneg_neg,
        C.conj_invol, hdot_db] at h
    have h0 : (2 : R) * 0 = 0 := by grind
    rw [h0, C.smul_zero, C.add_comm] at h
    exact hneg_unique (C.mul (C.mul b l) (C.mul d l)) (C.mul (C.conj d) b) h
  -- Assemble the full bilinear expansion
  rw [C.mul_add_left, C.mul_add_right, C.mul_add_right, h1, h2, h3, C.mul_add_left]
  rw [C.add_assoc, C.add_comm (C.mul (C.mul b (C.conj c)) l),
      C.add_assoc, C.add_comm (C.mul (C.mul d a) l),
      C.add_assoc, ← C.add_assoc (C.mul a c),
      C.add_comm (C.mul (C.mul b (C.conj c)) l), C.add_assoc]

/-! ## 5. The Exact Breakdown Ladder (`R → C → H → O → S`) -/

/-! ### Level 0: Reals (`CD R 0`) — commutative, associative, trivial conjugation -/

theorem cd0_comm {R : Type} [CommRing R] (x y : CD R 0) :
    cdMul x y = cdMul y x := by simp only [cdMul]; grind

theorem cd0_assoc {R : Type} [CommRing R] (x y z : CD R 0) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by simp only [cdMul]; grind

theorem cd0_normSq_mul {R : Type} [CommRing R] (x y : CD R 0) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by simp only [cdNormSq, cdMul]; grind

/-! ### Level 1: Complex (`CD R 1`) — conjugation becomes non-trivial; still commutative, associative, normed -/

def cI {R : Type} [CommRing R] : CD R 1 := (0, 1)

theorem cd1_conj_nontrivial : cdConj (cI : CD Int 1) ≠ cI := by
  decide

theorem cd1_comm {R : Type} [CommRing R] (x y : CD R 1) :
    cdMul x y = cdMul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [cdMul, cdConj, cdSub, cdAdd, Prod.mk.injEq]; grind

theorem cd1_assoc {R : Type} [CommRing R] (x y z : CD R 1) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [cdMul, cdConj, cdSub, cdAdd, Prod.mk.injEq]; grind

theorem cd1_normSq_mul {R : Type} [CommRing R] (x y : CD R 1) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [cdNormSq, cdMul, cdConj, cdSub, cdAdd]; grind

/-! ### Level 2: Quaternions (`CD R 2`) — commutativity BREAKS; associative & normed (Euler 4-square) -/

def q1 {R : Type} [CommRing R] : CD R 2 := ((1, 0), (0, 0))
def qI {R : Type} [CommRing R] : CD R 2 := ((0, 1), (0, 0))
def qJ {R : Type} [CommRing R] : CD R 2 := ((0, 0), (1, 0))
def qK {R : Type} [CommRing R] : CD R 2 := ((0, 0), (0, 1))

theorem qI_mul_qJ {R : Type} [CommRing R] : cdMul (qI : CD R 2) qJ = qK := by
  simp only [qI, qJ, qK, cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

theorem qJ_mul_qI {R : Type} [CommRing R] : cdMul (qJ : CD R 2) qI = cdNeg qK := by
  simp only [qI, qJ, qK, cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

/-- Commutativity breaks strictly at Level 2 (Quaternions): `i*j = k ≠ -k = j*i`. -/
theorem cd2_not_comm : cdMul (qI : CD Int 2) qJ ≠ cdMul qJ qI := by
  decide

theorem cd2_assoc {R : Type} [CommRing R] (x y z : CD R 2) :
    cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

/-- Euler's 4-square identity over any commutative ring `R`. -/
theorem cd2_normSq_mul {R : Type} [CommRing R] (x y : CD R 2) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only [cdNormSq, cdMul, cdConj, cdNeg, cdSub, cdAdd]; grind

/-! ### Level 3: Octonions (`CD R 3`) — associativity BREAKS; alternative & normed (Degen 8-square) -/

def o0 {R : Type} [CommRing R] : CD R 3 := (q1, cdZero)
def o1 {R : Type} [CommRing R] : CD R 3 := (qI, cdZero)
def o2 {R : Type} [CommRing R] : CD R 3 := (qJ, cdZero)
def o3 {R : Type} [CommRing R] : CD R 3 := (qK, cdZero)
def o4 {R : Type} [CommRing R] : CD R 3 := (cdZero, q1)
def o5 {R : Type} [CommRing R] : CD R 3 := (cdZero, qI)
def o6 {R : Type} [CommRing R] : CD R 3 := (cdZero, qJ)
def o7 {R : Type} [CommRing R] : CD R 3 := (cdZero, qK)

/-- Associativity breaks strictly at Level 3 (Octonions): `(o1 * o2) * o4 ≠ o1 * (o2 * o4)`. -/
theorem cd3_not_assoc :
    cdMul (cdMul (o1 : CD Int 3) o2) o4 ≠ cdMul o1 (cdMul o2 o4) := by
  decide

/-- Degen's 8-square identity over any commutative ring `R`. -/
theorem cd3_normSq_mul {R : Type} [CommRing R] (x y : CD R 3) :
    cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdNormSq, cdMul, cdConj, cdNeg, cdSub, cdAdd]; grind

/-- Octonion conjugate-left recovery: `x̄(xy) = ‖x‖² y`. -/
theorem cd3_conj_mul_left {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdConj x) (cdMul x y) = cdScale (cdNormSq x) y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, cdScale, cdNormSq, Prod.mk.injEq]; grind

/-- Octonion left-conjugate recovery: `x(x̄y) = ‖x‖² y`. -/
theorem cd3_mul_conj_left {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul x (cdMul (cdConj x) y) = cdScale (cdNormSq x) y := by
  have h := cd3_conj_mul_left (cdConj x) y
  rw [cdConj_involutive, cdNormSq_conj] at h
  exact h

/-- Octonion right-conjugate recovery: `(yx)x̄ = ‖x‖² y`. -/
theorem cd3_mul_conj_right {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y x) (cdConj x) = cdScale (cdNormSq x) y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, cdScale, cdNormSq, Prod.mk.injEq]; grind

/-- Octonion conjugate-right recovery: `(yx̄)x = ‖x‖² y`. -/
theorem cd3_conj_mul_right {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y (cdConj x)) x = cdScale (cdNormSq x) y := by
  have h := cd3_mul_conj_right (cdConj x) y
  rw [cdConj_involutive, cdNormSq_conj] at h
  exact h

/-- Left alternativity of the octonions: `x(xy) = (xx)y`. -/
theorem cd3_left_alt {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul x (cdMul x y) = cdMul (cdMul x x) y := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

/-- Right alternativity of the octonions: `(yx)x = y(xx)`. -/
theorem cd3_right_alt {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul y x) x = cdMul y (cdMul x x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

/-- Flexibility of the octonions: `(xy)x = x(yx)`. -/
theorem cd3_flexible {R : Type} [CommRing R] (x y : CD R 3) :
    cdMul (cdMul x y) x = cdMul x (cdMul y x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdSub, cdAdd, Prod.mk.injEq]; grind

/-! ### Level 4: Sedenions (`CD R 4`) — norm preservation BREAKS and zero divisors appear -/

/-- Canonical sedenion zero-divisor probe `A = (o1, o2)` (`‖A‖² = 2`). -/
def sedWitnessA {R : Type} [CommRing R] : CD R 4 := (o1, o2)

/-- Canonical sedenion blind state `X = (o4, -o7)` (`‖X‖² = 2`). -/
def sedWitnessX {R : Type} [CommRing R] : CD R 4 := (o4, cdNeg o7)

theorem sedWitness_mul_zero {R : Type} [CommRing R] :
    cdMul (sedWitnessA : CD R 4) sedWitnessX = cdZero := by
  simp only [sedWitnessA, sedWitnessX, o1, o2, o4, o7, q1, qI, qJ, qK,
             cdMul, cdConj, cdNeg, cdSub, cdAdd, cdZero, Prod.mk.injEq]
  grind

theorem sedWitness_norms {R : Type} [CommRing R] :
    cdNormSq (sedWitnessA : CD R 4) = 2 ∧ cdNormSq (sedWitnessX : CD R 4) = 2 := by
  simp only [sedWitnessA, sedWitnessX, o1, o2, o4, o7, q1, qI, qJ, qK,
             cdNormSq, cdNeg, cdZero]
  grind

/-! ## 6. The Exact Hurwitz Dichotomy Across All `n : Nat` (Over `Int`) -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m => exact Int.natCast_nonneg (m * m)
  | negSucc m => exact Int.natCast_nonneg ((m + 1) * (m + 1))

theorem cdNormSq_nonneg_int : {n : Nat} → (x : CD Int n) → 0 ≤ cdNormSq x
  | 0, x => int_sq_nonneg x
  | _ + 1, (a, b) => by
      have ha := cdNormSq_nonneg_int a
      have hb := cdNormSq_nonneg_int b
      simp only [cdNormSq]; omega

theorem cdNormSq_eq_zero_iff_int : {n : Nat} → (x : CD Int n) →
    cdNormSq x = 0 ↔ x = cdZero
  | 0, x => by
      simp only [cdNormSq, cdZero]
      constructor
      · intro h
        have h' := Int.mul_eq_zero.mp h
        exact h'.elim id id
      · intro h; rw [h]; rfl
  | _ + 1, (a, b) => by
      simp only [cdNormSq, cdZero, Prod.mk.injEq]
      have ha := cdNormSq_nonneg_int a
      have hb := cdNormSq_nonneg_int b
      constructor
      · intro h
        have ha0 : cdNormSq a = 0 := by omega
        have hb0 : cdNormSq b = 0 := by omega
        exact ⟨(cdNormSq_eq_zero_iff_int a).mp ha0, (cdNormSq_eq_zero_iff_int b).mp hb0⟩
      · rintro ⟨ha0, hb0⟩
        rw [(cdNormSq_eq_zero_iff_int a).mpr ha0, (cdNormSq_eq_zero_iff_int b).mpr hb0]
        rfl

/-- Every level `n ≥ 4` inherits nonzero zero divisors via subalgebra embedding. -/
theorem cd_has_zero_divisors_ge4 (n : Nat) (hn : 4 ≤ n) :
    ∃ A X : CD Int n, A ≠ cdZero ∧ X ≠ cdZero ∧ cdMul A X = cdZero := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
  refine ⟨cdEmbedUp k sedWitnessA, cdEmbedUp k sedWitnessX, ?_, ?_, ?_⟩
  · intro h
    have hnorm : cdNormSq (cdEmbedUp k (sedWitnessA : CD Int 4)) = 0 := by
      rw [h, cdNormSq_zero]
    rw [cdEmbedUp_normSq, sedWitness_norms.1] at hnorm
    omega
  · intro h
    have hnorm : cdNormSq (cdEmbedUp k (sedWitnessX : CD Int 4)) = 0 := by
      rw [h, cdNormSq_zero]
    rw [cdEmbedUp_normSq, sedWitness_norms.2] at hnorm
    omega
  · rw [← cdEmbedUp_mul, sedWitness_mul_zero, cdEmbedUp_zero]

/-- **Hurwitz Dichotomy (Norm Preservation):**
    Across the entire infinite Cayley–Dickson tower `CD Int n`, multiplication
    preserves squared norm (`‖xy‖² = ‖x‖²‖y‖²`) **if and only if** `n ≤ 3`
    (dimensions `1, 2, 4, 8`: Reals, Complex, Quaternions, Octonions). -/
theorem hurwitz_cd_norm_dichotomy (n : Nat) :
    (∀ x y : CD Int n, cdNormSq (cdMul x y) = cdNormSq x * cdNormSq y) ↔ n ≤ 3 := by
  constructor
  · intro hnorm
    if hle : n ≤ 3 then
      exact hle
    else
      have hn : 4 ≤ n := by omega
      obtain ⟨A, X, hA, hX, hAX⟩ := cd_has_zero_divisors_ge4 n hn
      have hmul := hnorm A X
      rw [hAX, cdNormSq_zero] at hmul
      have hzero : cdNormSq A = 0 ∨ cdNormSq X = 0 := Int.mul_eq_zero.mp hmul.symm
      cases hzero with
      | inl h0 => exact absurd ((cdNormSq_eq_zero_iff_int A).mp h0) hA
      | inr h0 => exact absurd ((cdNormSq_eq_zero_iff_int X).mp h0) hX
  · intro hle
    match n with
    | 0 => exact cd0_normSq_mul
    | 1 => exact cd1_normSq_mul
    | 2 => exact cd2_normSq_mul
    | 3 => exact cd3_normSq_mul
    | _ + 4 => omega

/-- **Hurwitz Dichotomy (No Zero Divisors):**
    Across the entire infinite Cayley–Dickson tower `CD Int n`, multiplication
    is free of zero divisors (`xy = 0 → x = 0 ∨ y = 0`) **if and only if** `n ≤ 3`. -/
theorem hurwitz_cd_no_zero_divisors_dichotomy (n : Nat) :
    (∀ x y : CD Int n, cdMul x y = cdZero → x = cdZero ∨ y = cdZero) ↔ n ≤ 3 := by
  constructor
  · intro hnozd
    if hle : n ≤ 3 then
      exact hle
    else
      have hn : 4 ≤ n := by omega
      obtain ⟨A, X, hA, hX, hAX⟩ := cd_has_zero_divisors_ge4 n hn
      cases hnozd A X hAX with
      | inl h => exact absurd h hA
      | inr h => exact absurd h hX
  · intro hle x y hxy
    have hnorm := (hurwitz_cd_norm_dichotomy n).mpr hle x y
    rw [hxy, cdNormSq_zero] at hnorm
    cases Int.mul_eq_zero.mp hnorm.symm with
    | inl h0 => exact Or.inl ((cdNormSq_eq_zero_iff_int x).mp h0)
    | inr h0 => exact Or.inr ((cdNormSq_eq_zero_iff_int y).mp h0)

/-! ## 5. Moufang `Spin(8)` Triality at `8D` & Qualitative Closure at `16D` -/

/-- **Bridge from Layer 2 (`QuarterTurn` → `CD R 1`):**
    Level `1` of the inductive Cayley–Dickson tower `CD R 1` IS literally `QuarterTurn.Pair R`:
    its multiplication is `complexMul`, left-multiplying by `(0, 1)` IS the quarter-turn `J`,
    and its inner product and squared norm match `pairDot` and `pairNormSq` identically. -/
theorem cd1_eq_quarterTurn {R : Type} [CommRing R] (u v : CD R 1) :
    cdMul (n := 1) u v = IdentityGenerator.QuarterTurn.complexMul u v ∧
    cdMul (n := 1) (0, 1) v = IdentityGenerator.QuarterTurn.J v ∧
    cdDot (n := 1) u v = IdentityGenerator.QuarterTurn.pairDot u v ∧
    cdNormSq (n := 1) v = IdentityGenerator.QuarterTurn.pairNormSq v := by
  rcases u with ⟨u0, u1⟩
  rcases v with ⟨v0, v1⟩
  simp only [cdMul, cdConj, cdAdd, cdSub, cdDot, cdNormSq,
             IdentityGenerator.QuarterTurn.complexMul,
             IdentityGenerator.QuarterTurn.J,
             IdentityGenerator.QuarterTurn.pairDot,
             IdentityGenerator.QuarterTurn.pairNormSq,
             Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

/-- **Middle Moufang Triality Identity on Octonions (`CD R 3`):**
    `(x y)(z x) = x ((y z) x)` — generating `Spin(8)` triality (`8_v × 8_+ → 8_-`). -/
theorem cd3_moufang_middle {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul (cdMul x y) (cdMul z x) = cdMul x (cdMul (cdMul y z) x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]
  grind

/-- **Left Moufang Triality Identity on Octonions (`CD R 3`):**
    `x (y (x z)) = ((x y) x) z`. -/
theorem cd3_moufang_left {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul x (cdMul y (cdMul x z)) = cdMul (cdMul (cdMul x y) x) z := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]
  grind

/-- **Right Moufang Triality Identity on Octonions (`CD R 3`):**
    `((x y) z) y = x (y (z y))`. -/
theorem cd3_moufang_right {R : Type} [CommRing R] (x y z : CD R 3) :
    cdMul (cdMul (cdMul x y) z) y = cdMul x (cdMul y (cdMul z y)) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
  rcases z with ⟨⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩, ⟨⟨z4, z5⟩, ⟨z6, z7⟩⟩⟩
  simp only [cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]
  grind

/-- **Qualitative Closure of the Infinite Cayley–Dickson Tower at `16D` (`n = 4`):**
    For EVERY `n ≥ 4`, `CD Int n` is simultaneously non-commutative, non-associative,
    non-norm-preserving, and possesses nonzero zero divisors — no qualitatively new
    algebraic property breaks above `16D`. -/
theorem tower_qualitative_closure (n : Nat) (hn : 4 ≤ n) :
    (∃ a b : CD Int n, cdMul a b ≠ cdMul b a) ∧
    (∃ a b c : CD Int n, cdMul (cdMul a b) c ≠ cdMul a (cdMul b c)) ∧
    (¬ ∀ a b : CD Int n, cdNormSq (cdMul a b) = cdNormSq a * cdNormSq b) ∧
    (∃ a b : CD Int n, a ≠ cdZero ∧ b ≠ cdZero ∧ cdMul a b = cdZero) := by
  refine ⟨?_, ?_, ?_, cd_has_zero_divisors_ge4 n hn⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
    have hab : cdMul (qI : CD Int 2) qJ ≠ cdMul qJ qI := by decide
    refine ⟨cdEmbedUp k (qI : CD Int 2), cdEmbedUp k (qJ : CD Int 2), fun h => hab ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
    have habc : cdMul (cdMul (o1 : CD Int 3) o2) o4 ≠ cdMul o1 (cdMul o2 o4) := by decide
    refine ⟨cdEmbedUp k (o1 : CD Int 3), cdEmbedUp k (o2 : CD Int 3), cdEmbedUp k (o4 : CD Int 3), fun h => habc ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · intro hnorm
    have hle := (hurwitz_cd_norm_dichotomy n).mp hnorm
    omega

end IdentityGenerator.CayleyDickson
