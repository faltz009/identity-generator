import IdentityGenerator.CayleyDickson

/-!
# Layer 4 — Recovering Identity Past `8D`: Complementarity, `1/2` Balance & `2^k` Recovery

Past the `8D` Hurwitz ceiling, some nonzero references have blind spots
(`A · X = 0` for a nonzero `X`).
Asking *"what is the minimum needed to recover identity when one reference is no
longer enough — and across composite nets of arbitrary depth `2^{k+3}`?"* yields
three distinct, machine-checked laws:

1. **Complementarity Enables Exact Recovery Even Without Orthogonality (ALL `k : Nat`):**
   At level `k + 3` (`8, 16, 32, 64, ...`), the complete family of `2^k` sign-scheduled
   references conserves total squared norm (`2^k ‖A‖² ‖X‖²`) and reconstructs every
   state identically (`decode_readings_exact`, `readings_determine_int_state`), even
   when the references are NOT perpendicular (`pathion_nonorthogonal_recovery_witness`).
   For each depth there is a reference that needs every scheduled reading
   (`worst_case_every_sign_necessary`).
2. **Recursive `1/2` Balance ⟺ Pairwise `90°` Reference Orthogonality:**
   Assuming `x + x = 0 → x = 0` in `R`, `observers_orthogonal_iff_balanced` proves
   at every depth `k` that the `2^k` references are mutually `90°` perpendicular
   **if and only if** every recursive split down to the `8D` octonion blocks divides
   squared norm equally (`1/2` balance).
3. **Purely Imaginary, Perpendicular, `1/2`-Balanced Zero Divisors Determine Blindness:**
   Every sedenion zero divisor sits on the `1/2` equator (`sedenion_zd_forces_half_equator`),
   splitting `16 = 8 + 4 + 4` via anti-associativity (`sedenion_zd_iff_anti_assoc`,
   `sedenion_zd_kernel_4d_orth_int`), while `sedenion_complementarity_duality`
   (`A'·X' = (A·X)'`) proves complementary reference pairs `(A, A')` and complementary
   object pairs `(X, X')` (wave/particle, hot/cold, light/dark) are exact duals.
   Also proves the unified Hopf map (`S¹→S¹, S³→S², S⁷→S⁴, S¹⁵→S⁸`) and the quadratic
   `2 ↔ 1/2` scale law (`pythagorean_orthogonal_sum`, `quadratic_scale_invariance_half_law`).
-/

namespace IdentityGenerator.HopfAndSedenions

open Lean.Grind
open IdentityGenerator.CayleyDickson

/-! ## 1. Unified Hopf Spin Map and the `45°` Equator -/

/-- Vertical Hopf spin coordinate: `‖u‖² - ‖v‖²` (Spin UP > 0, Spin DOWN < 0,
    light-cone equator = 0). -/
def hopfSpin {R : Type} [CommRing R] {n : Nat} (x : CD R (n + 1)) : R :=
  cdNormSq x.1 - cdNormSq x.2

/-- Horizontal Hopf base coordinate: `2 u v̄ ∈ CD R n`. -/
def hopfBase {R : Type} [CommRing R] {n : Nat} (x : CD R (n + 1)) : CD R n :=
  cdScale 2 (cdMul x.1 (cdConj x.2))

/-- The unified Hopf projection `CD R (n + 1) → R × CD R n`. -/
def hopfMap {R : Type} [CommRing R] {n : Nat} (x : CD R (n + 1)) : R × CD R n :=
  (hopfSpin x, hopfBase x)

/-- The perpendicular partner `A' = (u, -v)` of `A = (u, v)`. -/
def cdPartner {R : Type} [CommRing R] {n : Nat} (x : CD R (n + 1)) : CD R (n + 1) :=
  (x.1, cdNeg x.2)

/-- **Unified Hopf Sphere-Preservation Theorem:**
    Whenever level `n` is norm-preserving, `hopfMap` maps every sphere of
    radius `r` in `CD R (n + 1)` onto the sphere of radius `r²` in `R × CD R n`. -/
theorem hopf_sphere_preservation {R : Type} [CommRing R] {n : Nat}
    (hNorm : ∀ a b : CD R n, cdNormSq (cdMul a b) = cdNormSq a * cdNormSq b)
    (x : CD R (n + 1)) :
    hopfSpin x * hopfSpin x + cdNormSq (hopfBase x) = cdNormSq x * cdNormSq x := by
  rcases x with ⟨u, v⟩
  simp only [hopfSpin, hopfBase, cdNormSq, cdNormSq_scale, hNorm, cdNormSq_conj]
  grind

theorem hopf_S1_to_S1 {R : Type} [CommRing R] (x : CD R 1) :
    hopfSpin x * hopfSpin x + cdNormSq (hopfBase x) = cdNormSq x * cdNormSq x :=
  hopf_sphere_preservation cd0_normSq_mul x

theorem hopf_S3_to_S2 {R : Type} [CommRing R] (x : CD R 2) :
    hopfSpin x * hopfSpin x + cdNormSq (hopfBase x) = cdNormSq x * cdNormSq x :=
  hopf_sphere_preservation cd1_normSq_mul x

theorem hopf_S7_to_S4 {R : Type} [CommRing R] (x : CD R 3) :
    hopfSpin x * hopfSpin x + cdNormSq (hopfBase x) = cdNormSq x * cdNormSq x :=
  hopf_sphere_preservation cd2_normSq_mul x

theorem hopf_S15_to_S8 {R : Type} [CommRing R] (x : CD R 4) :
    hopfSpin x * hopfSpin x + cdNormSq (hopfBase x) = cdNormSq x * cdNormSq x :=
  hopf_sphere_preservation cd3_normSq_mul x

/-- **Einstein `c = 1` Spin Budget:** On a unit shell `‖u‖² + ‖v‖² = 1`,
    pure internal clock (`v = 0`) sits at Spin UP `+1`, pure spatial motion
    (`u = 0`) sits at Spin DOWN `-1`, and equal split (`‖u‖² = ‖v‖²`, `45°`
    light cone) sits at exact zero spin. -/
theorem hopf_einstein_budget {R : Type} [CommRing R] {n : Nat}
    (u v : CD R n) (hUnit : cdNormSq u + cdNormSq v = 1) :
    (v = cdZero → hopfSpin (u, v) = 1) ∧
    (u = cdZero → hopfSpin (u, v) = -1) ∧
    (cdNormSq u = cdNormSq v → hopfSpin (u, v) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv; rw [hv, cdNormSq_zero] at hUnit
    simp only [hopfSpin, hv, cdNormSq_zero]; grind
  · intro hu; rw [hu, cdNormSq_zero] at hUnit
    simp only [hopfSpin, hu, cdNormSq_zero]; grind
  · intro heq; simp only [hopfSpin]; grind

/-- **Why negation learns nothing:** `A` and `-A` have the exact same Hopf projection. -/
theorem hopf_blind_to_negation {R : Type} [CommRing R] {n : Nat} (x : CD R (n + 1)) :
    hopfMap (cdNeg x) = hopfMap x := by
  rcases x with ⟨u, v⟩
  simp only [hopfMap, hopfSpin, hopfBase, cdNeg, cdNormSq_neg, cdConj_neg,
             cdMul_neg_left, cdMul_neg_right, cdNeg_neg]

/-- Helper: `cdDot a (-b) = - cdDot a b`. -/
theorem cdDot_neg_right {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdDot x (cdNeg y) = - cdDot x y
  | 0, x, y => by simp only [cdDot, cdNeg]; grind
  | _ + 1, (a, b), (c, d) => by
      simp only [cdDot, cdNeg, cdDot_neg_right a c, cdDot_neg_right b d]; grind

/-- **Equatorial Perpendicularity → Base Antipode:**
    For any equatorial element `A = (u, v)` (`‖u‖² = ‖v‖²`), its partner
    `A' = (u, -v)` is strictly perpendicular in total space (`⟨A, A'⟩ = 0`)
    and projects to the exact antipode on the Hopf base (`h(A') = -h(A)`). -/
theorem hopf_equator_antipode {R : Type} [CommRing R] {n : Nat} (u v : CD R n)
    (hEq : cdNormSq u = cdNormSq v) :
    cdDot (u, v) (cdPartner (u, v)) = 0 ∧
    hopfSpin (cdPartner (u, v)) = 0 ∧
    hopfBase (cdPartner (u, v)) = cdNeg (hopfBase (u, v)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cdPartner, cdDot, cdDot_self, cdDot_neg_right]; grind
  · simp only [cdPartner, hopfSpin, cdNormSq_neg]; grind
  · simp only [cdPartner, hopfBase, cdConj_neg, cdMul_neg_right, cdScale_neg]

/-! ## 2. The Universal `2^k`-Observer Complementarity Theorem (All `k : Nat`) -/

/-- A `k`-bit Walsh–Hadamard observer parity schedule (`2^k` distinct observers
    at Cayley–Dickson level `k + 3`). -/
inductive ObsSign : Nat → Type where
  | base : ObsSign 0
  | flip (s : Bool) {k : Nat} (rest : ObsSign k) : ObsSign (k + 1)

/-- The complete list of all `2^k` observer parity schedules at depth `k`. -/
def allObsSigns : (k : Nat) → List (ObsSign k)
  | 0     => [.base]
  | k + 1 => (allObsSigns k).map (.flip false) ++ (allObsSigns k).map (.flip true)

theorem allObsSigns_length (k : Nat) : (allObsSigns k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [allObsSigns, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Construct the observer corresponding to sign schedule `s` from base state `A`. -/
def mkObserver {R : Type} [CommRing R] :
    {k : Nat} → ObsSign k → CD R (k + 3) → CD R (k + 3)
  | 0,     .base,        x      => x
  | _ + 1, .flip false r, (a, b) => (mkObserver r a, mkObserver r b)
  | _ + 1, .flip true  r, (a, b) => (mkObserver r a, cdNeg (mkObserver r b))

/-- Helper: sum of a list of scalars in `R`. -/
def ringSum {R : Type} [CommRing R] : List R → R
  | []      => 0
  | x :: xs => x + ringSum xs

theorem ringSum_append {R : Type} [CommRing R] (xs ys : List R) :
    ringSum (xs ++ ys) = ringSum xs + ringSum ys := by
  induction xs with
  | nil => simp only [List.nil_append, ringSum]; grind
  | cons x xs ih => simp only [List.cons_append, ringSum, ih]; grind

theorem ringSum_add {R : Type} [CommRing R] {α : Type} (l : List α) (f g : α → R) :
    ringSum (l.map (fun x => f x + g x)) = ringSum (l.map f) + ringSum (l.map g) := by
  induction l with
  | nil => simp only [List.map_nil, ringSum]; grind
  | cons x xs ih => simp only [List.map_cons, ringSum, ih]; grind

theorem ringSum_scale {R : Type} [CommRing R] {α : Type} (c : R) (l : List α) (f : α → R) :
    ringSum (l.map (fun x => c * f x)) = c * ringSum (l.map f) := by
  induction l with
  | nil => simp only [List.map_nil, ringSum]; grind
  | cons x xs ih => simp only [List.map_cons, ringSum, ih]; grind

/-- Helper: sum of a list of elements in `CD R n`. -/
def cdListSum {R : Type} [CommRing R] {n : Nat} : List (CD R n) → CD R n
  | []      => cdZero
  | x :: xs => cdAdd x (cdListSum xs)

theorem cdListSum_append {R : Type} [CommRing R] {n : Nat} (xs ys : List (CD R n)) :
    cdListSum (xs ++ ys) = cdAdd (cdListSum xs) (cdListSum ys) := by
  induction xs with
  | nil => simp only [List.nil_append, cdListSum, cdAdd_zero_left]
  | cons x xs ih => simp only [List.cons_append, cdListSum, ih, cdAdd_assoc]

theorem cdListSum_add {R : Type} [CommRing R] {n : Nat} {α : Type}
    (l : List α) (f g : α → CD R n) :
    cdListSum (l.map (fun x => cdAdd (f x) (g x))) =
      cdAdd (cdListSum (l.map f)) (cdListSum (l.map g)) := by
  induction l with
  | nil => simp only [List.map_nil, cdListSum, cdAdd_zero_left]
  | cons x xs ih =>
      simp only [List.map_cons, cdListSum, ih]
      exact cdAdd_four_swap _ _ _ _

theorem cdScale_cdZero {R : Type} [CommRing R] (c : R) : {n : Nat} →
    cdScale c (cdZero : CD R n) = cdZero
  | 0 => by simp only [cdScale, cdZero]; grind
  | _ + 1 => by simp only [cdScale, cdZero, cdScale_cdZero c]

theorem cdListSum_scale {R : Type} [CommRing R] {n : Nat} {α : Type}
    (c : R) (l : List α) (f : α → CD R n) :
    cdListSum (l.map (fun x => cdScale c (f x))) = cdScale c (cdListSum (l.map f)) := by
  induction l with
  | nil => simp only [List.map_nil, cdListSum, cdScale_cdZero]
  | cons x xs ih => simp only [List.map_cons, cdListSum, ih, cdScale_add_right]

theorem cdListSum_pair {R : Type} [CommRing R] {n : Nat} {α : Type}
    (l : List α) (f g : α → CD R n) :
    cdListSum (n := n + 1) (l.map (fun x => ((f x, g x) : CD R (n + 1)))) =
      ((cdListSum (l.map f), cdListSum (l.map g)) : CD R (n + 1)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, cdListSum, ih, cdAdd]

/-- Scalar `2^k` in any commutative ring `R`. -/
def pow2R {R : Type} [CommRing R] : Nat → R
  | 0     => 1
  | k + 1 => 2 * pow2R k

theorem cdMul_pair {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdMul (n := n + 1) (a, b) (c, d) =
      (cdSub (cdMul a c) (cdMul (cdConj d) b),
       cdAdd (cdMul d a) (cdMul b (cdConj c))) := rfl

theorem cdZero_pair {R : Type} [CommRing R] {n : Nat} :
    (cdZero : CD R (n + 1)) = (cdZero, cdZero) := rfl

theorem cdConj_pair {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdConj (n := n + 1) (a, b) = (cdConj a, cdNeg b) := rfl

theorem cdNeg_pair {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdNeg (n := n + 1) (a, b) = (cdNeg a, cdNeg b) := rfl

theorem cdAdd_pair {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (n := n + 1) (a, b) (c, d) = (cdAdd a c, cdAdd b d) := rfl

theorem cdNormSq_pair {R : Type} [CommRing R] {n : Nat} (a b : CD R n) :
    cdNormSq (n := n + 1) (a, b) = cdNormSq a + cdNormSq b := rfl

theorem cdScale_pair {R : Type} [CommRing R] {n : Nat} (s : R) (a b : CD R n) :
    cdScale (n := n + 1) s (a, b) = (cdScale s a, cdScale s b) := rfl

/-- Single-step parallelogram pairing for left multiplication by `(a, ±b)`. -/
theorem step_norm_left {R : Type} [CommRing R] {n : Nat} (a b x y : CD R n) :
    cdNormSq (n := n + 1) (cdMul (n := n + 1) (a, b) (x, y)) +
    cdNormSq (n := n + 1) (cdMul (n := n + 1) (a, cdNeg b) (x, y)) =
      2 * (cdNormSq (cdMul a x) + cdNormSq (cdMul (cdConj y) b) +
           cdNormSq (cdMul y a) + cdNormSq (cdMul b (cdConj x))) := by
  simp only [cdMul, cdNormSq, cdMul_neg_left, cdMul_neg_right,
             cdSub_eq_add_neg, cdNeg_neg]
  have h1 := cd_parallelogram (cdMul a x) (cdMul (cdConj y) b)
  have h2 := cd_parallelogram (cdMul y a) (cdMul b (cdConj x))
  rw [cdSub_eq_add_neg] at h1 h2
  grind

/-- Single-step parallelogram pairing for right multiplication by `(a, ±b)`. -/
theorem step_norm_right {R : Type} [CommRing R] {n : Nat} (x y a b : CD R n) :
    cdNormSq (n := n + 1) (cdMul (n := n + 1) (x, y) (a, b)) +
    cdNormSq (n := n + 1) (cdMul (n := n + 1) (x, y) (a, cdNeg b)) =
      2 * (cdNormSq (cdMul x a) + cdNormSq (cdMul (cdConj b) y) +
           cdNormSq (cdMul b x) + cdNormSq (cdMul y (cdConj a))) := by
  simp only [cdMul, cdNormSq, cdConj_neg, cdMul_neg_left,
             cdSub_eq_add_neg, cdNeg_neg]
  have h1 := cd_parallelogram (cdMul x a) (cdMul (cdConj b) y)
  have h2 := cd_parallelogram (cdMul b x) (cdMul y (cdConj a))
  rw [cdSub_eq_add_neg] at h1 h2
  have hcomm : cdAdd (cdNeg (cdMul b x)) (cdMul y (cdConj a)) =
               cdAdd (cdMul y (cdConj a)) (cdNeg (cdMul b x)) := cdAdd_comm _ _
  have hneg : cdNormSq (cdAdd (cdMul y (cdConj a)) (cdNeg (cdMul b x))) =
              cdNormSq (cdAdd (cdMul b x) (cdNeg (cdMul y (cdConj a)))) := by
    rw [← cdNormSq_neg, cdNeg_add, cdNeg_neg, cdAdd_comm]
  rw [hcomm, hneg]
  grind

/-- Helper: conjugation commutes with `mkObserver` for norm checks (`‖O‖²` is unaffected,
    and `cdConj (mkObserver s a)` has the exact same norm distribution). -/
theorem cdConj_mkObserver_norm_step {R : Type} [CommRing R] :
    (k : Nat) →
    (∀ A X : CD R (k + 3),
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul (mkObserver s A) X)) =
        pow2R k * (cdNormSq A * cdNormSq X)) ∧
    (∀ A X : CD R (k + 3),
      ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul X (mkObserver s A))) =
        pow2R k * (cdNormSq X * cdNormSq A))
  | 0 => by
      constructor
      · intro A X
        simp only [allObsSigns, List.map_cons, List.map_nil, ringSum, mkObserver,
                   pow2R, cd3_normSq_mul]
        grind
      · intro A X
        simp only [allObsSigns, List.map_cons, List.map_nil, ringSum, mkObserver,
                   pow2R, cd3_normSq_mul]
        grind
  | k + 1 => by
      have ih := cdConj_mkObserver_norm_step (R := R) k
      have ihL := ih.1
      have ihR := ih.2
      -- Also deduce the conjugated-observer variants via `cdNormSq (cdConj z) = cdNormSq z`
      -- and `cdConj (x * y) = ȳ * x̄`:
      have ihConjL : ∀ A X : CD R (k + 3),
          ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul (cdConj (mkObserver s A)) X)) =
            pow2R k * (cdNormSq A * cdNormSq X) := by
        intro A X
        have h : ∀ s : ObsSign k,
            cdNormSq (cdMul (cdConj (mkObserver s A)) X) =
            cdNormSq (cdMul (cdConj X) (mkObserver s A)) := by
          intro s
          rw [← cdNormSq_conj (cdMul (cdConj (mkObserver s A)) X), cdConj_mul, cdConj_involutive]
        simp only [h]
        rw [ihR A (cdConj X), cdNormSq_conj]; grind
      have ihConjR : ∀ A X : CD R (k + 3),
          ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul X (cdConj (mkObserver s A)))) =
            pow2R k * (cdNormSq X * cdNormSq A) := by
        intro A X
        have h : ∀ s : ObsSign k,
            cdNormSq (cdMul X (cdConj (mkObserver s A))) =
            cdNormSq (cdMul (mkObserver s A) (cdConj X)) := by
          intro s
          rw [← cdNormSq_conj (cdMul X (cdConj (mkObserver s A))), cdConj_mul, cdConj_involutive]
        simp only [h]
        rw [ihL A (cdConj X), cdNormSq_conj]; grind
      constructor
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, ringSum_append, List.map_map, List.map_map, ← ringSum_add]
        have hstep : ∀ s : ObsSign k,
            cdNormSq (cdMul (mkObserver (ObsSign.flip false s) (a, b)) (x, y)) +
            cdNormSq (cdMul (mkObserver (ObsSign.flip true s) (a, b)) (x, y)) =
            2 * (cdNormSq (cdMul (mkObserver s a) x) +
                 cdNormSq (cdMul (cdConj y) (mkObserver s b)) +
                 cdNormSq (cdMul y (mkObserver s a)) +
                 cdNormSq (cdMul (mkObserver s b) (cdConj x))) := by
          intro s
          exact step_norm_left (mkObserver s a) (mkObserver s b) x y
        simp only [Function.comp_def, hstep]
        rw [ringSum_scale, ringSum_add, ringSum_add, ringSum_add,
            ihL a x, ihR b (cdConj y), ihR a y, ihL b (cdConj x),
            cdNormSq_conj, cdNormSq_conj]
        change 2 * (pow2R k * (cdNormSq a * cdNormSq x) +
                    pow2R k * (cdNormSq y * cdNormSq b) +
                    pow2R k * (cdNormSq y * cdNormSq a) +
                    pow2R k * (cdNormSq b * cdNormSq x)) =
               (2 * pow2R k) * ((cdNormSq a + cdNormSq b) * (cdNormSq x + cdNormSq y))
        grind
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, ringSum_append, List.map_map, List.map_map, ← ringSum_add]
        have hstep : ∀ s : ObsSign k,
            cdNormSq (cdMul (x, y) (mkObserver (ObsSign.flip false s) (a, b))) +
            cdNormSq (cdMul (x, y) (mkObserver (ObsSign.flip true s) (a, b))) =
            2 * (cdNormSq (cdMul x (mkObserver s a)) +
                 cdNormSq (cdMul (cdConj (mkObserver s b)) y) +
                 cdNormSq (cdMul (mkObserver s b) x) +
                 cdNormSq (cdMul y (cdConj (mkObserver s a)))) := by
          intro s
          exact step_norm_right x y (mkObserver s a) (mkObserver s b)
        simp only [Function.comp_def, hstep]
        rw [ringSum_scale, ringSum_add, ringSum_add, ringSum_add,
            ihR a x, ihConjL b y, ihL b x, ihConjR a y]
        change 2 * (pow2R k * (cdNormSq x * cdNormSq a) +
                    pow2R k * (cdNormSq b * cdNormSq y) +
                    pow2R k * (cdNormSq b * cdNormSq x) +
                    pow2R k * (cdNormSq y * cdNormSq a)) =
               (2 * pow2R k) * ((cdNormSq x + cdNormSq y) * (cdNormSq a + cdNormSq b))
        grind

/-- **Universal `2^k`-Observer Norm Conservation Theorem (ALL `k : Nat`):**
    At level `k + 3` (dimension `2^{k+3}`: 8D, 16D, 32D, 64D, ...), the `2^k`
    Walsh–Hadamard observers conserve squared norm identically on both left
    and right multiplication:
      `∑_{s} ‖O_s(A) · X‖² = 2^k ‖A‖² ‖X‖²`. -/
theorem tower_norm_conservation_all {R : Type} [CommRing R] (k : Nat)
    (A X : CD R (k + 3)) :
    ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul (mkObserver s A) X)) =
      pow2R k * (cdNormSq A * cdNormSq X) ∧
    ringSum ((allObsSigns k).map fun s => cdNormSq (cdMul X (mkObserver s A))) =
      pow2R k * (cdNormSq X * cdNormSq A) :=
  ⟨(cdConj_mkObserver_norm_step k).1 A X, (cdConj_mkObserver_norm_step k).2 A X⟩

/-! ### Universal `2^k`-Observer Exact Algebraic State Recovery (All `k : Nat`) -/

/-- Helper cancellation identity: `(p - q) + (p + q) = 2p`. -/
theorem cdAdd_sub_cancel {R : Type} [CommRing R] {n : Nat} (p q : CD R n) :
    cdAdd (cdAdd p (cdNeg q)) (cdAdd p q) = cdScale 2 p := by
  rw [cdAdd_four_swap, cdAdd_comm (cdNeg q) q, cdAdd_neg_cancel, cdAdd_zero_right, cdScale_two]

theorem cdAdd_plus_minus_cancel {R : Type} [CommRing R] {n : Nat} (p q : CD R n) :
    cdAdd (cdAdd p q) (cdAdd p (cdNeg q)) = cdScale 2 p := by
  rw [cdAdd_comm, cdAdd_sub_cancel]

/-- Four-term pair cancellation: `((a - b) + (c + d)) + ((a + b) + (-c + d)) = 2(a + d)`. -/
theorem cdPair_cancel_1 {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd (cdAdd a (cdNeg b)) (cdAdd c d))
          (cdAdd (cdAdd a b) (cdAdd (cdNeg c) d)) =
      cdScale 2 (cdAdd a d) := by
  rw [cdAdd_four_swap, cdAdd_sub_cancel a b, cdAdd_four_swap,
      cdAdd_neg_cancel c, cdAdd_zero_left, ← cdScale_two d, ← cdScale_add_right]

/-- Four-term pair cancellation: `((a + b) + (-c + d)) + ((a - b) + (c + d)) = 2(a + d)`. -/
theorem cdPair_cancel_2 {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd (cdAdd a b) (cdAdd (cdNeg c) d))
          (cdAdd (cdAdd a (cdNeg b)) (cdAdd c d)) =
      cdScale 2 (cdAdd a d) := by
  rw [cdAdd_comm, cdPair_cancel_1]

/-- Four-term pair cancellation: `((a + b) + (c + d)) + ((a - b) + (-c + d)) = 2(a + d)`. -/
theorem cdPair_cancel_3 {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd (cdAdd a b) (cdAdd c d))
          (cdAdd (cdAdd a (cdNeg b)) (cdAdd (cdNeg c) d)) =
      cdScale 2 (cdAdd a d) := by
  rw [cdAdd_four_swap, cdAdd_plus_minus_cancel a b, cdAdd_four_swap,
      cdAdd_neg_cancel c, cdAdd_zero_left, ← cdScale_two d, ← cdScale_add_right]

/-- Four-term pair cancellation: `((a - b) + (-c + d)) + ((a + b) + (c + d)) = 2(a + d)`. -/
theorem cdPair_cancel_4 {R : Type} [CommRing R] {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd (cdAdd a (cdNeg b)) (cdAdd (cdNeg c) d))
          (cdAdd (cdAdd a b) (cdAdd c d)) =
      cdScale 2 (cdAdd a d) := by
  rw [cdAdd_comm, cdPair_cancel_3]

/-- Step 1 of recovery: `P̄₊(P₊ Z) + P̄₋(P₋ Z)`. -/
theorem step_rec_1 {R : Type} [CommRing R] {n : Nat} (a b x y : CD R n) :
    cdAdd (n := n + 1)
          (cdMul (n := n + 1) (cdConj (n := n + 1) (a, b)) (cdMul (n := n + 1) (a, b) (x, y)))
          (cdMul (n := n + 1) (cdConj (n := n + 1) (a, cdNeg b)) (cdMul (n := n + 1) (a, cdNeg b) (x, y))) =
      ((cdScale 2 (cdAdd (cdMul (cdConj a) (cdMul a x)) (cdMul (cdMul x (cdConj b)) b)),
        cdScale 2 (cdAdd (cdMul (cdMul y a) (cdConj a)) (cdMul b (cdMul (cdConj b) y)))) : CD R (n + 1)) := by
  simp only [cdConj_pair, cdMul_pair, cdAdd_pair, cdSub_eq_add_neg, cdConj_add, cdConj_neg,
             cdConj_mul, cdConj_involutive, cdMul_add_left, cdMul_add_right,
             cdMul_neg_left, cdMul_neg_right, cdNeg_add, cdNeg_neg, Prod.mk.injEq]
  constructor
  · exact cdPair_cancel_1 _ _ _ _
  · exact cdPair_cancel_2 _ _ _ _

/-- Step 2 of recovery: `P₊(P̄₊ Z) + P₋(P̄₋ Z)`. -/
theorem step_rec_2 {R : Type} [CommRing R] {n : Nat} (a b x y : CD R n) :
    cdAdd (n := n + 1)
          (cdMul (n := n + 1) (a, b) (cdMul (n := n + 1) (cdConj (n := n + 1) (a, b)) (x, y)))
          (cdMul (n := n + 1) (a, cdNeg b) (cdMul (n := n + 1) (cdConj (n := n + 1) (a, cdNeg b)) (x, y))) =
      ((cdScale 2 (cdAdd (cdMul a (cdMul (cdConj a) x)) (cdMul (cdMul x (cdConj b)) b)),
        cdScale 2 (cdAdd (cdMul (cdMul y (cdConj a)) a) (cdMul b (cdMul (cdConj b) y)))) : CD R (n + 1)) := by
  simp only [cdConj_pair, cdMul_pair, cdAdd_pair, cdSub_eq_add_neg, cdConj_add, cdConj_neg,
             cdConj_mul, cdConj_involutive, cdMul_add_left, cdMul_add_right,
             cdMul_neg_left, cdMul_neg_right, cdNeg_add, cdNeg_neg, Prod.mk.injEq]
  constructor
  · exact cdPair_cancel_2 _ _ _ _
  · exact cdPair_cancel_1 _ _ _ _

/-- Step 3 of recovery: `(Z P₊) P̄₊ + (Z P₋) P̄₋`. -/
theorem step_rec_3 {R : Type} [CommRing R] {n : Nat} (a b x y : CD R n) :
    cdAdd (n := n + 1)
          (cdMul (n := n + 1) (cdMul (n := n + 1) (x, y) (a, b)) (cdConj (n := n + 1) (a, b)))
          (cdMul (n := n + 1) (cdMul (n := n + 1) (x, y) (a, cdNeg b)) (cdConj (n := n + 1) (a, cdNeg b))) =
      ((cdScale 2 (cdAdd (cdMul (cdMul x a) (cdConj a)) (cdMul (cdConj b) (cdMul b x))),
        cdScale 2 (cdAdd (cdMul b (cdMul (cdConj b) y)) (cdMul (cdMul y (cdConj a)) a))) : CD R (n + 1)) := by
  simp only [cdConj_pair, cdMul_pair, cdAdd_pair, cdSub_eq_add_neg, cdConj_neg,
             cdConj_involutive, cdMul_add_left, cdMul_add_right, cdMul_neg_left,
             cdMul_neg_right, cdNeg_add, cdNeg_neg, Prod.mk.injEq]
  constructor
  · rw [cdAdd_comm (cdMul (cdConj b) (cdMul b x)) (cdMul (cdConj b) (cdMul y (cdConj a))),
        cdAdd_comm (cdMul (cdConj b) (cdMul b x)) (cdNeg (cdMul (cdConj b) (cdMul y (cdConj a))))]
    exact cdPair_cancel_1 _ _ _ _
  · rw [cdAdd_comm (cdNeg (cdMul b (cdMul x a))) (cdMul b (cdMul (cdConj b) y)),
        cdAdd_comm (cdMul b (cdMul x a)) (cdMul b (cdMul (cdConj b) y))]
    exact cdPair_cancel_1 _ _ _ _

/-- Step 4 of recovery: `(Z P̄₊) P₊ + (Z P̄₋) P₋`. -/
theorem step_rec_4 {R : Type} [CommRing R] {n : Nat} (a b x y : CD R n) :
    cdAdd (n := n + 1)
          (cdMul (n := n + 1) (cdMul (n := n + 1) (x, y) (cdConj (n := n + 1) (a, b))) (a, b))
          (cdMul (n := n + 1) (cdMul (n := n + 1) (x, y) (cdConj (n := n + 1) (a, cdNeg b))) (a, cdNeg b)) =
      ((cdScale 2 (cdAdd (cdMul (cdMul x (cdConj a)) a) (cdMul (cdConj b) (cdMul b x))),
        cdScale 2 (cdAdd (cdMul b (cdMul (cdConj b) y)) (cdMul (cdMul y a) (cdConj a)))) : CD R (n + 1)) := by
  simp only [cdConj_pair, cdMul_pair, cdAdd_pair, cdSub_eq_add_neg, cdConj_neg,
             cdConj_involutive, cdMul_add_left, cdMul_add_right, cdMul_neg_left,
             cdMul_neg_right, cdNeg_add, cdNeg_neg, Prod.mk.injEq]
  constructor
  · rw [cdAdd_comm (cdMul (cdConj b) (cdMul b x)) (cdNeg (cdMul (cdConj b) (cdMul y a))),
        cdAdd_comm (cdMul (cdConj b) (cdMul b x)) (cdMul (cdConj b) (cdMul y a))]
    exact cdPair_cancel_2 _ _ _ _
  · rw [cdAdd_comm (cdMul b (cdMul x (cdConj a))) (cdMul b (cdMul (cdConj b) y)),
        cdAdd_comm (cdNeg (cdMul b (cdMul x (cdConj a)))) (cdMul b (cdMul (cdConj b) y))]
    exact cdPair_cancel_2 _ _ _ _

/-- Simultaneous inductive proof of all 4 exact state recovery identities across
    EVERY level `k : Nat` (`8, 16, 32, 64, ...`). -/
theorem tower_recovery_quad {R : Type} [CommRing R] : (k : Nat) →
    (∀ A Z : CD R (k + 3),
      cdListSum ((allObsSigns k).map fun s =>
        cdMul (cdConj (mkObserver s A)) (cdMul (mkObserver s A) Z)) =
        cdScale (pow2R k * cdNormSq A) Z) ∧
    (∀ A Z : CD R (k + 3),
      cdListSum ((allObsSigns k).map fun s =>
        cdMul (mkObserver s A) (cdMul (cdConj (mkObserver s A)) Z)) =
        cdScale (pow2R k * cdNormSq A) Z) ∧
    (∀ A Z : CD R (k + 3),
      cdListSum ((allObsSigns k).map fun s =>
        cdMul (cdMul Z (mkObserver s A)) (cdConj (mkObserver s A))) =
        cdScale (pow2R k * cdNormSq A) Z) ∧
    (∀ A Z : CD R (k + 3),
      cdListSum ((allObsSigns k).map fun s =>
        cdMul (cdMul Z (cdConj (mkObserver s A))) (mkObserver s A)) =
        cdScale (pow2R k * cdNormSq A) Z)
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A Z
        simp only [allObsSigns, List.map_cons, List.map_nil, cdListSum, mkObserver,
                   cdAdd_zero_right, pow2R, cd3_conj_mul_left]
        have h1 : (1 : R) * cdNormSq A = cdNormSq A := by grind
        rw [h1]
      · intro A Z
        simp only [allObsSigns, List.map_cons, List.map_nil, cdListSum, mkObserver,
                   cdAdd_zero_right, pow2R, cd3_mul_conj_left]
        have h1 : (1 : R) * cdNormSq A = cdNormSq A := by grind
        rw [h1]
      · intro A Z
        simp only [allObsSigns, List.map_cons, List.map_nil, cdListSum, mkObserver,
                   cdAdd_zero_right, pow2R, cd3_mul_conj_right]
        have h1 : (1 : R) * cdNormSq A = cdNormSq A := by grind
        rw [h1]
      · intro A Z
        simp only [allObsSigns, List.map_cons, List.map_nil, cdListSum, mkObserver,
                   cdAdd_zero_right, pow2R, cd3_conj_mul_right]
        have h1 : (1 : R) * cdNormSq A = cdNormSq A := by grind
        rw [h1]
  | k + 1 => by
      have ih := tower_recovery_quad (R := R) k
      have ih1 := ih.1
      have ih2 := ih.2.1
      have ih3 := ih.2.2.1
      have ih4 := ih.2.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
        have hst : ∀ s : ObsSign k,
            cdAdd (cdMul (cdConj (mkObserver (ObsSign.flip false s) (a, b)))
                         (cdMul (mkObserver (ObsSign.flip false s) (a, b)) (x, y)))
                  (cdMul (cdConj (mkObserver (ObsSign.flip true s) (a, b)))
                         (cdMul (mkObserver (ObsSign.flip true s) (a, b)) (x, y))) =
            ((cdScale 2 (cdAdd (cdMul (cdConj (mkObserver s a)) (cdMul (mkObserver s a) x))
                               (cdMul (cdMul x (cdConj (mkObserver s b))) (mkObserver s b))),
              cdScale 2 (cdAdd (cdMul (cdMul y (mkObserver s a)) (cdConj (mkObserver s a)))
                               (cdMul (mkObserver s b) (cdMul (cdConj (mkObserver s b)) y)))) : CD R (k + 4)) :=
          fun s => step_rec_1 (mkObserver s a) (mkObserver s b) x y
        simp only [Function.comp_def, hst]
        rw [cdListSum_pair (n := k + 3), cdListSum_scale, cdListSum_scale,
            cdListSum_add, cdListSum_add, ih1, ih4, ih3, ih2,
            ← cdScale_add_left, ← cdScale_add_left, ← cdScale_mul, ← cdScale_mul]
        have hmul : 2 * (pow2R k * cdNormSq a + pow2R k * cdNormSq b) =
                    (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        rw [hmul]; rfl
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
        have hst : ∀ s : ObsSign k,
            cdAdd (cdMul (mkObserver (ObsSign.flip false s) (a, b))
                         (cdMul (cdConj (mkObserver (ObsSign.flip false s) (a, b))) (x, y)))
                  (cdMul (mkObserver (ObsSign.flip true s) (a, b))
                         (cdMul (cdConj (mkObserver (ObsSign.flip true s) (a, b))) (x, y))) =
            ((cdScale 2 (cdAdd (cdMul (mkObserver s a) (cdMul (cdConj (mkObserver s a)) x))
                               (cdMul (cdMul x (cdConj (mkObserver s b))) (mkObserver s b))),
              cdScale 2 (cdAdd (cdMul (cdMul y (cdConj (mkObserver s a))) (mkObserver s a))
                               (cdMul (mkObserver s b) (cdMul (cdConj (mkObserver s b)) y)))) : CD R (k + 4)) :=
          fun s => step_rec_2 (mkObserver s a) (mkObserver s b) x y
        simp only [Function.comp_def, hst]
        rw [cdListSum_pair (n := k + 3), cdListSum_scale, cdListSum_scale,
            cdListSum_add, cdListSum_add, ih2, ih4, ih4, ih2,
            ← cdScale_add_left, ← cdScale_add_left, ← cdScale_mul, ← cdScale_mul]
        have hmul : 2 * (pow2R k * cdNormSq a + pow2R k * cdNormSq b) =
                    (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        rw [hmul]; rfl
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
        have hst : ∀ s : ObsSign k,
            cdAdd (cdMul (cdMul (x, y) (mkObserver (ObsSign.flip false s) (a, b)))
                         (cdConj (mkObserver (ObsSign.flip false s) (a, b))))
                  (cdMul (cdMul (x, y) (mkObserver (ObsSign.flip true s) (a, b)))
                         (cdConj (mkObserver (ObsSign.flip true s) (a, b)))) =
            ((cdScale 2 (cdAdd (cdMul (cdMul x (mkObserver s a)) (cdConj (mkObserver s a)))
                               (cdMul (cdConj (mkObserver s b)) (cdMul (mkObserver s b) x))),
              cdScale 2 (cdAdd (cdMul (mkObserver s b) (cdMul (cdConj (mkObserver s b)) y))
                               (cdMul (cdMul y (cdConj (mkObserver s a))) (mkObserver s a)))) : CD R (k + 4)) :=
          fun s => step_rec_3 (mkObserver s a) (mkObserver s b) x y
        simp only [Function.comp_def, hst]
        rw [cdListSum_pair (n := k + 3), cdListSum_scale, cdListSum_scale,
            cdListSum_add, cdListSum_add, ih3, ih1, ih2, ih4,
            ← cdScale_add_left, ← cdScale_add_left, ← cdScale_mul, ← cdScale_mul]
        have hmul1 : 2 * (pow2R k * cdNormSq a + pow2R k * cdNormSq b) =
                     (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        have hmul2 : 2 * (pow2R k * cdNormSq b + pow2R k * cdNormSq a) =
                     (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        rw [hmul1, hmul2]; rfl
      · intro (a, b) (x, y)
        rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
        have hst : ∀ s : ObsSign k,
            cdAdd (cdMul (cdMul (x, y) (cdConj (mkObserver (ObsSign.flip false s) (a, b))))
                         (mkObserver (ObsSign.flip false s) (a, b)))
                  (cdMul (cdMul (x, y) (cdConj (mkObserver (ObsSign.flip true s) (a, b))))
                         (mkObserver (ObsSign.flip true s) (a, b))) =
            ((cdScale 2 (cdAdd (cdMul (cdMul x (cdConj (mkObserver s a))) (mkObserver s a))
                               (cdMul (cdConj (mkObserver s b)) (cdMul (mkObserver s b) x))),
              cdScale 2 (cdAdd (cdMul (mkObserver s b) (cdMul (cdConj (mkObserver s b)) y))
                               (cdMul (cdMul y (mkObserver s a)) (cdConj (mkObserver s a))))) : CD R (k + 4)) :=
          fun s => step_rec_4 (mkObserver s a) (mkObserver s b) x y
        simp only [Function.comp_def, hst]
        rw [cdListSum_pair (n := k + 3), cdListSum_scale, cdListSum_scale,
            cdListSum_add, cdListSum_add, ih4, ih1, ih2, ih3,
            ← cdScale_add_left, ← cdScale_add_left, ← cdScale_mul, ← cdScale_mul]
        have hmul1 : 2 * (pow2R k * cdNormSq a + pow2R k * cdNormSq b) =
                     (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        have hmul2 : 2 * (pow2R k * cdNormSq b + pow2R k * cdNormSq a) =
                     (2 * pow2R k) * (cdNormSq a + cdNormSq b) := by grind
        rw [hmul1, hmul2]; rfl

/-- **Universal `2^k`-Observer State Recovery Theorem (ALL `k : Nat`):**
    Even though single observers have zero divisors for every level `n ≥ 4`,
    summing `Ō_s (O_s Z)` over the `2^k` Walsh–Hadamard observers reconstructs
    `Z` with zero information loss: `∑ Ō_s (O_s Z) = 2^k ‖A‖² Z`. -/
theorem tower_state_recovery_all {R : Type} [CommRing R] (k : Nat)
    (A Z : CD R (k + 3)) :
    cdListSum ((allObsSigns k).map fun s =>
      cdMul (cdConj (mkObserver s A)) (cdMul (mkObserver s A) Z)) =
      cdScale (pow2R k * cdNormSq A) Z :=
  (tower_recovery_quad k).1 A Z

/-! ### Explicit 16D Sedenion Corollaries (`k = 1`) and 32D Pathion Separation (`k = 2`) -/

/-- **16D Sedenion 2-Observer Norm Conservation:**
    `‖AX‖² + ‖A'X‖² = 2‖A‖²‖X‖²` for ALL sedenions `A, X ∈ CD R 4`. -/
theorem sedenion_2observer_conservation {R : Type} [CommRing R] (A X : CD R 4) :
    cdNormSq (cdMul A X) + cdNormSq (cdMul (cdPartner A) X) =
      2 * (cdNormSq A * cdNormSq X) := by
  have h := (tower_norm_conservation_all 1 A X).1
  rcases A with ⟨u, v⟩
  change ringSum [cdNormSq (cdMul (n := 4) (u, v) X),
                  cdNormSq (cdMul (n := 4) (u, cdNeg v) X)] =
         pow2R 1 * (cdNormSq (n := 4) (u, v) * cdNormSq X) at h
  simp only [ringSum, pow2R, cdPartner] at h ⊢
  grind

/-- **16D Sedenion 2-Observer Exact State Recovery:**
    `Ā(AX) + Ā'(A'X) = 2‖A‖² X` for ALL sedenions `A, X ∈ CD R 4`. -/
theorem sedenion_2observer_recovery {R : Type} [CommRing R] (A X : CD R 4) :
    cdAdd (cdMul (cdConj A) (cdMul A X))
          (cdMul (cdConj (cdPartner A)) (cdMul (cdPartner A) X)) =
      cdScale (2 * cdNormSq A) X := by
  have h := tower_state_recovery_all 1 A X
  rcases A with ⟨u, v⟩
  change cdListSum (n := 4)
          [cdMul (n := 4) (cdConj (n := 4) (u, v)) (cdMul (n := 4) (u, v) X),
           cdMul (n := 4) (cdConj (n := 4) (u, cdNeg v)) (cdMul (n := 4) (u, cdNeg v) X)] =
         cdScale (pow2R 1 * cdNormSq (n := 4) (u, v)) X at h
  simp only [cdListSum, pow2R, cdAdd_zero_right, cdPartner] at h ⊢
  have h2 : (2 : R) * 1 * cdNormSq (n := 4) (u, v) = 2 * cdNormSq (n := 4) (u, v) := by grind
  rw [h2] at h
  exact h

/-- **Blind Spot → Maximum Brightness:** Whenever observer `A` is completely
    blind to `X` (`AX = 0`), its perpendicular partner `A'` sees maximum
    intensity `‖A'X‖² = 2‖A‖²‖X‖²` and recovers `X` single-handedly. -/
theorem sedenion_blind_implies_max_partner {R : Type} [CommRing R] (A X : CD R 4)
    (hBlind : cdMul A X = cdZero) :
    cdNormSq (cdMul (cdPartner A) X) = 2 * (cdNormSq A * cdNormSq X) ∧
    cdMul (cdConj (cdPartner A)) (cdMul (cdPartner A) X) = cdScale (2 * cdNormSq A) X := by
  have hN := sedenion_2observer_conservation A X
  have hR := sedenion_2observer_recovery A X
  rw [hBlind, cdNormSq_zero] at hN
  rw [hBlind, cdMul_zero_right, cdAdd_zero_left] at hR
  exact ⟨by grind, hR⟩

/-- **32D Pathion Separation:** At level 5 (32D), the pair `(P, P')` can fail
    norm conservation. The full four-view bound follows from
    `tower_norm_conservation_all` and `worst_case_every_sign_necessary` below. -/
theorem pathion_2observer_fails :
    ∃ P Z : CD Int 5,
      cdNormSq (cdMul P Z) + cdNormSq (cdMul (cdPartner P) Z) ≠
        2 * (cdNormSq P * cdNormSq Z) := by
  refine ⟨(sedWitnessA, cdZero), (sedWitnessX, cdZero), ?_⟩
  decide

/-- **Exact Bi-Directional Reversal (`2`-Observer Complementarity ⟺ Hurwitz Ceiling):**
    Across ALL levels `n : Nat` of the infinite tower, exact 2-observer state recovery
    `Ā(AX) + Ā'(A'X) = 2‖A‖² X` holds at `CD Int (n + 1)` **if and only if** `n ≤ 3`
    (i.e. the rung immediately below is a normed division algebra `ℝ, ℂ, ℍ, 𝕆`).
    Complementarity at `16D` strictly reverses back down to Hurwitz's `8D` ceiling. -/
theorem two_observer_recovery_iff_hurwitz (n : Nat) :
    (∀ A X : CD Int (n + 1),
      cdAdd (cdMul (cdConj A) (cdMul A X))
            (cdMul (cdConj (cdPartner A)) (cdMul (cdPartner A) X)) =
        cdScale (2 * cdNormSq A) X) ↔ n ≤ 3 := by
  constructor
  · intro hall
    match Nat.decLe n 3 with
    | isTrue h => exact h
    | isFalse hgt =>
      exfalso
      have hk : ∃ k : Nat, n = 4 + k := ⟨n - 4, by omega⟩
      rcases hk with ⟨k, rfl⟩
      have hspec := hall (cdEmbedUp (k + 1) (sedWitnessA : CD Int 4))
                         (cdEmbedUp (k + 1) (sedWitnessX : CD Int 4))
      have hmul0 : cdMul (cdEmbedUp (k + 1) (sedWitnessA : CD Int 4))
                         (cdEmbedUp (k + 1) (sedWitnessX : CD Int 4)) = cdZero := by
        rw [← cdEmbedUp_mul, sedWitness_mul_zero, cdEmbedUp_zero]
      have hpart : cdPartner (cdEmbedUp (k + 1) (sedWitnessA : CD Int 4)) =
                   cdEmbedUp (k + 1) (sedWitnessA : CD Int 4) := by
        simp only [cdEmbedUp, cdEmbed, cdPartner, cdNeg_zero]
      rw [hpart, hmul0, cdMul_zero_right, cdAdd_zero_left] at hspec
      have hnorm := congrArg cdNormSq hspec
      rw [cdNormSq_zero, cdNormSq_scale, cdEmbedUp_normSq, cdEmbedUp_normSq,
          sedWitness_norms.1, sedWitness_norms.2] at hnorm
      omega
  · intro hle
    match n, hle with
    | 0, _ =>
        intro A X
        rcases A with ⟨a0, a1⟩; rcases X with ⟨x0, x1⟩
        simp only [cdPartner, cdAdd, cdSub, cdMul, cdConj, cdNeg, cdScale, cdNormSq,
                   Prod.mk.injEq]; grind
    | 1, _ =>
        intro A X
        rcases A with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases X with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
        simp only [cdPartner, cdAdd, cdSub, cdMul, cdConj, cdNeg, cdScale, cdNormSq,
                   Prod.mk.injEq]; grind
    | 2, _ =>
        intro A X
        have h1 : cdMul (cdConj A) (cdMul A X) = cdScale (cdNormSq A) X :=
          cd3_conj_mul_left A X
        have h2 : cdMul (cdConj (cdPartner A)) (cdMul (cdPartner A) X) =
                  cdScale (cdNormSq (cdPartner A)) X :=
          cd3_conj_mul_left (cdPartner A) X
        have hp : cdNormSq (cdPartner A) = cdNormSq A := by
          rcases A with ⟨u, v⟩; rw [cdPartner, cdNormSq_pair, cdNormSq_neg]; rfl
        rw [h1, h2, hp, ← cdScale_add_left]
        have htwo : cdNormSq A + cdNormSq A = 2 * cdNormSq A := by grind
        rw [htwo]
    | 3, _ => exact sedenion_2observer_recovery

/-! ## 3. Sedenion Zero-Divisor Characterization (`16 = 8 + 4 + 4` Anti-Associativity) -/

/-- **Anti-Associativity Theorem for 16D Sedenions:**
    For any unit purely imaginary octonions `u, v` and sedenion probe `A = (u, v)`,
    a sedenion `X = (p, q)` lies in the kernel (`A * X = 0`) **if and only if**
    1. `q = (v p̄) u`, and
    2. `(u p) v = - u (p v)` (exact anti-associativity with `u` and `v`). -/
theorem sedenion_zd_iff_anti_assoc {R : Type} [CommRing R]
    (u v p q : CD R 3)
    (huImag : cdIsImag u) (hvImag : cdIsImag v)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1) :
    cdMul (n := 4) (u, v) (p, q) = cdZero ↔
      q = cdMul (cdMul v (cdConj p)) u ∧
      cdMul (cdMul u p) v = cdNeg (cdMul u (cdMul p v)) := by
  have hsub0 : ∀ {n : Nat} (a b : CD R n), cdSub a b = cdZero ↔ a = b := by
    intro n a b
    constructor
    · intro h
      have h' := congrArg (fun z => cdAdd z b) h
      rw [cdAdd_zero_left, cdSub_eq_add_neg, cdAdd_assoc,
          cdAdd_comm (cdNeg b) b, cdAdd_neg_cancel, cdAdd_zero_right] at h'
      exact h'
    · intro h; rw [h, cdSub_self]
  have hadd0 : ∀ {n : Nat} (a b : CD R n), cdAdd a b = cdZero ↔ a = cdNeg b := by
    intro n a b
    constructor
    · intro h
      have h' := congrArg (fun z => cdAdd z (cdNeg b)) h
      rw [cdAdd_zero_left, cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right] at h'
      exact h'
    · intro h; rw [h, cdAdd_comm, cdAdd_neg_cancel]
  change ((cdSub (cdMul u p) (cdMul (cdConj q) v),
           cdAdd (cdMul q u) (cdMul v (cdConj p))) : CD R 3 × CD R 3) = (cdZero, cdZero) ↔ _
  simp only [Prod.mk.injEq, hsub0, hadd0]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : q = cdMul (cdMul v (cdConj p)) u := by
      have hstep := congrArg (fun z => cdMul z (cdConj u)) h2
      rw [cd3_mul_conj_right, huUnit, cdScale_one, huImag,
          cdMul_neg_left, cdMul_neg_right, cdNeg_neg] at hstep
      exact hstep
    have hqConj : cdConj q = cdMul u (cdMul p v) := by
      rw [hq, cdConj_mul, cdConj_mul, cdConj_involutive, huImag, hvImag,
          cdMul_neg_left, cdMul_neg_right, cdMul_neg_right, cdNeg_neg]
    rw [hqConj] at h1
    have hanti := congrArg (fun z => cdMul z (cdConj v)) h1
    rw [cd3_mul_conj_right, hvUnit, cdScale_one, hvImag, cdMul_neg_right] at hanti
    have hanti' := congrArg cdNeg hanti
    rw [cdNeg_neg] at hanti'
    exact ⟨hq, hanti'⟩
  · rintro ⟨hq, hanti⟩
    have hqConj : cdConj q = cdMul u (cdMul p v) := by
      rw [hq, cdConj_mul, cdConj_mul, cdConj_involutive, huImag, hvImag,
          cdMul_neg_left, cdMul_neg_right, cdMul_neg_right, cdNeg_neg]
    constructor
    · rw [hqConj]
      have hstep := congrArg (fun z => cdMul z (cdConj v)) hanti
      rw [cd3_mul_conj_right, hvUnit, cdScale_one, hvImag,
          cdMul_neg_left, cdMul_neg_right, cdNeg_neg] at hstep
      exact hstep
    · rw [hq]
      have hstep := cd3_mul_conj_right u (cdMul v (cdConj p))
      rw [huUnit, cdScale_one, huImag, cdMul_neg_right] at hstep
      have hstep' := congrArg cdNeg hstep
      rw [cdNeg_neg] at hstep'
      exact hstep'

/-- Exact octonion associator dot-product identities isolating the 4D quaternion
    subalgebra `span(1, u, v, u*v)` inside `O`: for any imaginary orthogonal
    `u, v` and ANY octonion `p`, the inner products of `(up)v + u(pv)` with
    `uv, v, u, 1` read off the 4 coordinates of `p` along `{1, u, v, uv}`. -/
theorem octonion_anti_assoc_orth_identities {R : Type} [CommRing R]
    (u v p : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0)
    (huvOrth : cdDot u v = 0) :
    let W := cdAdd (cdMul (cdMul u p) v) (cdMul u (cdMul p v))
    cdDot W (cdMul u v) = 2 * cdDot p cdOne * cdNormSq u * cdNormSq v ∧
    cdDot W v           = - (2 * cdDot p u * cdNormSq v) ∧
    cdDot W u           = - (2 * cdDot p v * cdNormSq u) ∧
    cdDot W cdOne       = 2 * cdDot p (cdMul u v) := by
  rcases u with ⟨⟨⟨u0, u1⟩, ⟨u2, u3⟩⟩, ⟨⟨u4, u5⟩, ⟨u6, u7⟩⟩⟩
  rcases v with ⟨⟨⟨v0, v1⟩, ⟨v2, v3⟩⟩, ⟨⟨v4, v5⟩, ⟨v6, v7⟩⟩⟩
  rcases p with ⟨⟨⟨p0, p1⟩, ⟨p2, p3⟩⟩, ⟨⟨p4, p5⟩, ⟨p6, p7⟩⟩⟩
  simp only [cdRe] at huRe hvRe
  subst huRe; subst hvRe
  simp only [cdDot, cdNormSq, cdMul, cdConj, cdNeg, cdAdd, cdSub,
             cdOne, cdZero] at huvOrth ⊢
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- Helper: an octonion `x` is purely imaginary (`x̄ = -x`) iff its real part `cdRe x = 0`
    iff `cdDot x 1 = 0` (over `Int`). -/
theorem cd3_isImag_iff_re_zero_int (x : CD Int 3) :
    cdIsImag x ↔ cdRe x = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [cdIsImag, cdConj, cdNeg, cdRe, Prod.mk.injEq]
  grind

theorem cd3_isImag_iff_dot_one_int (x : CD Int 3) :
    cdIsImag x ↔ cdDot x cdOne = 0 := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [cdIsImag, cdConj, cdNeg, cdDot, cdOne, cdZero, Prod.mk.injEq]
  grind

/-- **Exact 4D Kernel Localization (16 = 8 + 4 + 4):**
    Whenever `X = (p, q)` lies in the sedenion zero-divisor kernel of a unit
    perpendicular imaginary pair `A = (u, v)`, `p` is orthogonal to the entire
    4D quaternion subalgebra `span(1, u, v, uv)` (in particular `p` is purely
    imaginary) over `Int`. -/
theorem sedenion_zd_kernel_4d_orth_int (u v p q : CD Int 3)
    (huImag : cdIsImag u) (hvImag : cdIsImag v)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0)
    (hZero : cdMul (n := 4) (u, v) (p, q) = cdZero) :
    cdDot p cdOne = 0 ∧
    cdDot p u = 0 ∧
    cdDot p v = 0 ∧
    cdDot p (cdMul u v) = 0 := by
  have ⟨_, hanti⟩ := (sedenion_zd_iff_anti_assoc u v p q huImag hvImag huUnit hvUnit).mp hZero
  have hW : cdAdd (cdMul (cdMul u p) v) (cdMul u (cdMul p v)) = cdZero := by
    rw [hanti, cdAdd_comm, cdAdd_neg_cancel]
  have huRe : cdRe u = 0 := (cd3_isImag_iff_re_zero_int u).mp huImag
  have hvRe : cdRe v = 0 := (cd3_isImag_iff_re_zero_int v).mp hvImag
  have hdots := octonion_anti_assoc_orth_identities u v p huRe hvRe huvOrth
  dsimp only at hdots
  rw [hW, huUnit, hvUnit] at hdots
  have hdot0 : ∀ (y : CD Int 3), cdDot (cdZero : CD Int 3) y = 0 := by
    intro ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
    simp only [cdDot, cdZero]; grind
  rw [hdot0, hdot0, hdot0, hdot0] at hdots
  omega

/-- **Two-Sided Sedenion Zero Divisors (`AX = 0 ↔ XA = 0`):**
    Every zero divisor `X` annihilated by a unit perpendicular imaginary
    probe `A = (u, v)` is purely imaginary (`X̄ = -X`), and consequently
    `A * X = 0 ↔ X * A = 0`. -/
theorem sedenion_zd_isImag_and_two_sided_int (u v p q : CD Int 3)
    (huImag : cdIsImag u) (hvImag : cdIsImag v)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0)
    (hZero : cdMul (n := 4) (u, v) (p, q) = cdZero) :
    cdIsImag (n := 4) (p, q) ∧ cdMul (n := 4) (p, q) (u, v) = cdZero := by
  have horth := sedenion_zd_kernel_4d_orth_int u v p q huImag hvImag huUnit hvUnit huvOrth hZero
  have hpImag : cdIsImag p := (cd3_isImag_iff_dot_one_int p).mpr horth.1
  have hXImag : cdIsImag (n := 4) (p, q) := by
    change ((cdConj p, cdNeg q) : CD Int 3 × CD Int 3) = (cdNeg p, cdNeg q)
    exact congrArg (fun z => (z, cdNeg q)) hpImag
  have hAImag : cdIsImag (n := 4) (u, v) := by
    change ((cdConj u, cdNeg v) : CD Int 3 × CD Int 3) = (cdNeg u, cdNeg v)
    exact congrArg (fun z => (z, cdNeg v)) huImag
  have hRev : cdMul (n := 4) (p, q) (u, v) = cdZero := by
    have hconj := congrArg (cdConj (n := 4)) hZero
    rw [cdConj_mul, cdConj_zero, hXImag, hAImag,
        cdMul_neg_left, cdMul_neg_right, cdNeg_neg] at hconj
    exact hconj
  exact ⟨hXImag, hRev⟩

/-! ## 4. The `1/2` Balance Equator of Sedenions & Forced `90°` Complementarity -/

/-- The inner product between a sedenion `A = (u, v)` and its flipped partner `A' = (u, -v)`
    is identically `‖u‖² - ‖v‖²`. -/
theorem sedenion_partner_dot_eq_diff {R : Type} [CommRing R] (u v : CD R 3) :
    cdDot (n := 4) (u, v) (u, cdNeg v) = cdNormSq u - cdNormSq v := by
  have h1 : cdDot (n := 4) (u, v) (u, cdNeg v) =
            cdDot u u + cdDot v (cdNeg v) := rfl
  rw [h1]
  have hdu : cdDot u u = cdNormSq u := by
    rcases u with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
    simp only [cdDot, cdNormSq]
  have hdv : cdDot v (cdNeg v) = -cdNormSq v := by
    rcases v with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
    simp only [cdDot, cdNeg, cdNormSq]; grind
  rw [hdu, hdv]; grind

/-- Orthogonality `A ⊥ A'` holds **if and only if** the two 8D halves have equal norm (`1/2` balance). -/
theorem sedenion_orth_partner_iff_equal_norm (u v : CD Int 3) :
    cdDot (n := 4) (u, v) (u, cdNeg v) = 0 ↔ cdNormSq u = cdNormSq v := by
  rw [sedenion_partner_dot_eq_diff]; omega

/-- **The `1/2` Equator Theorem for Sedenion Zero Divisors:**
    Every nonzero sedenion zero divisor `A = (u, v)` (`∃ X ≠ 0, A * X = 0`) is forced to
    balance its two 8D octonion halves identically: `‖u‖² = ‖v‖²`. -/
theorem sedenion_zd_equal_norm_int (u v p q : CD Int 3)
    (hX : ((p, q) : CD Int 4) ≠ (cdZero : CD Int 4))
    (hAX : cdMul (n := 4) (u, v) (p, q) = (cdZero : CD Int 4)) :
    cdNormSq u = cdNormSq v := by
  rw [cdMul_pair, cdZero_pair, Prod.mk.injEq] at hAX
  have h1 : cdMul u p = cdMul (cdConj q) v := by
    have hs := hAX.1
    have hadd := congrArg (fun w => cdAdd w (cdMul (cdConj q) v)) hs
    rw [cdSub_eq_add_neg, cdAdd_assoc, cdAdd_comm (cdNeg _), cdAdd_neg_cancel,
        cdAdd_zero_right, cdAdd_zero_left] at hadd
    exact hadd
  have h2 : cdMul q u = cdNeg (cdMul v (cdConj p)) := by
    have hs := hAX.2
    have hadd := congrArg (fun w => cdAdd w (cdNeg (cdMul v (cdConj p)))) hs
    rw [cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right, cdAdd_zero_left] at hadd
    exact hadd
  have hn1 : cdNormSq u * cdNormSq p = cdNormSq q * cdNormSq v := by
    have hn := congrArg cdNormSq h1
    rw [cd3_normSq_mul, cd3_normSq_mul, cdNormSq_conj] at hn; exact hn
  have hn2 : cdNormSq q * cdNormSq u = cdNormSq v * cdNormSq p := by
    have hn := congrArg cdNormSq h2
    rw [cd3_normSq_mul, cdNormSq_neg, cd3_normSq_mul, cdNormSq_conj] at hn; exact hn
  have hprod : (cdNormSq u - cdNormSq v) * (cdNormSq p + cdNormSq q) = 0 := by grind
  have hXnorm : cdNormSq p + cdNormSq q ≠ 0 := by
    intro h0
    have hX0 : cdNormSq (n := 4) (p, q) = 0 := h0
    exact hX ((cdNormSq_eq_zero_iff_int (n := 4) (p, q)).mp hX0)
  cases Int.mul_eq_zero.mp hprod with
  | inl hdiff => omega
  | inr hsum => exact absurd hsum hXnorm

/-- **Combined `1/2` Equator & Complementarity Lock:**
    For EVERY sedenion zero divisor `A = (u, v)`, both halves carry exactly `1/2` of the
    total squared norm (`2‖u‖² = 2‖v‖² = ‖A‖²`) AND the flipped observer `A' = (u, -v)`
    is automatically strictly `90°` perpendicular to `A` (`⟨A, A'⟩ = 0`). -/
theorem sedenion_zd_forces_half_equator (u v p q : CD Int 3)
    (hX : ((p, q) : CD Int 4) ≠ (cdZero : CD Int 4))
    (hAX : cdMul (n := 4) (u, v) (p, q) = (cdZero : CD Int 4)) :
    2 * cdNormSq u = cdNormSq (n := 4) (u, v) ∧
    2 * cdNormSq v = cdNormSq (n := 4) (u, v) ∧
    cdDot (n := 4) (u, v) (u, cdNeg v) = 0 := by
  have heq := sedenion_zd_equal_norm_int u v p q hX hAX
  have hnorm : cdNormSq (n := 4) (u, v) = cdNormSq u + cdNormSq v := rfl
  refine ⟨by omega, by omega, (sedenion_orth_partner_iff_equal_norm u v).mpr heq⟩

/-- **Observer–Object Complementarity Duality (`A' · X' = (A · X)'` & `‖A · X'‖² + ‖A · X‖² = 2‖A‖²‖X‖²`):**
    Flipping the partner half `X ↦ X' = (p, -q)` is an exact involution intertwining observer
    complementarity `(A, A')` with complementary object pairs `(X, X')` (e.g., bright/dark,
    hot/cold, wave/particle): what is blind in `X` to `A` appears at full strength in `X'`! -/
theorem sedenion_complementarity_duality {R : Type} [CommRing R] (A X : CD R 4) :
    cdMul (cdPartner A) (cdPartner X) = cdPartner (cdMul A X) ∧
    cdNormSq (cdMul A (cdPartner X)) + cdNormSq (cdMul A X) = 2 * (cdNormSq A * cdNormSq X) := by
  rcases A with ⟨u, v⟩
  rcases X with ⟨p, q⟩
  have hinter : cdMul (n := 4) (cdPartner (u, v)) (cdPartner (p, q)) =
      cdPartner (cdMul (n := 4) (u, v) (p, q)) := by
    change ((cdSub (cdMul u p) (cdMul (cdConj (cdNeg q)) (cdNeg v)),
             cdAdd (cdMul (cdNeg q) u) (cdMul (cdNeg v) (cdConj p))) : CD R 4) =
           (cdSub (cdMul u p) (cdMul (cdConj q) v),
            cdNeg (cdAdd (cdMul q u) (cdMul v (cdConj p))))
    rw [cdConj_neg, cdMul_neg_left, cdMul_neg_right, cdNeg_neg,
        cdMul_neg_left, cdMul_neg_left, cdNeg_add]
  have hnormPartner : ∀ Z : CD R 4, cdNormSq (cdPartner Z) = cdNormSq Z := by
    intro ⟨a, b⟩
    change cdNormSq a + cdNormSq (cdNeg b) = cdNormSq a + cdNormSq b
    rw [cdNormSq_neg]
  have hbook := sedenion_2observer_conservation (u, v) (cdPartner (p, q))
  rw [hinter, hnormPartner, hnormPartner] at hbook
  exact ⟨hinter, hbook⟩

/-! ## 4b. Recursive `1/2` Balance ⟺ Pairwise Orthogonality & Exact State Decoding (ALL Depths `k`) -/

/-- Recursive `1/2` balance condition: every doubling split down to the `8D` octonion
    blocks divides squared norm equally between both halves (`‖a‖² = ‖b‖²`). -/
def Balanced {R : Type} [CommRing R] : (k : Nat) → CD R (k + 3) → Prop
  | 0,     _      => True
  | k + 1, (a, b) => cdNormSq a = cdNormSq b ∧ Balanced k a ∧ Balanced k b

/-- Pairwise orthogonality of all `2^k` sign-scheduled observers at level `k + 3`. -/
def PairwiseOrthObservers {R : Type} [CommRing R] (k : Nat) (A : CD R (k + 3)) : Prop :=
  ∀ s t : ObsSign k, s ≠ t → cdDot (mkObserver s A) (mkObserver t A) = 0

/-- All-unflipped reference schedule at depth `k`. -/
def plainSign : (k : Nat) → ObsSign k
  | 0     => .base
  | k + 1 => .flip false (plainSign k)

/-- Every scheduled observer preserves squared norm: `‖O_s(A)‖² = ‖A‖²`. -/
theorem mkObserver_normSq {R : Type} [CommRing R] :
    {k : Nat} → (s : ObsSign k) → (A : CD R (k + 3)) →
      cdNormSq (mkObserver s A) = cdNormSq A
  | 0,     .base,        _      => rfl
  | _ + 1, .flip false s, (x, y) => by
      change cdNormSq (mkObserver s x) + cdNormSq (mkObserver s y) = cdNormSq x + cdNormSq y
      rw [mkObserver_normSq s x, mkObserver_normSq s y]
  | _ + 1, .flip true s,  (x, y) => by
      change cdNormSq (mkObserver s x) + cdNormSq (cdNeg (mkObserver s y)) = cdNormSq x + cdNormSq y
      rw [cdNormSq_neg, mkObserver_normSq s x, mkObserver_normSq s y]

/-- Recursive dot-product law between any two scheduled observers. -/
theorem mkObserver_dot_flips {R : Type} [CommRing R] {k : Nat}
    (i j : Bool) (s t : ObsSign k) (a b : CD R (k + 3)) :
    cdDot (mkObserver (.flip i s) (a, b)) (mkObserver (.flip j t) (a, b)) =
      cdDot (mkObserver s a) (mkObserver t a) +
        (if i = j then cdDot (mkObserver s b) (mkObserver t b)
         else -cdDot (mkObserver s b) (mkObserver t b)) := by
  have hneg (x y : CD R (k + 3)) : cdDot (cdNeg x) y = -cdDot x y := by
    rw [cdDot_comm, cdDot_neg_right, cdDot_comm y x]
  cases i <;> cases j
  · rfl
  · change _ + cdDot (mkObserver s b) (cdNeg (mkObserver t b)) = _
    rw [cdDot_neg_right]; rfl
  · change _ + cdDot (cdNeg (mkObserver s b)) (mkObserver t b) = _
    rw [hneg]; rfl
  · change _ + cdDot (cdNeg (mkObserver s b)) (cdNeg (mkObserver t b)) = _
    rw [hneg, cdDot_neg_right, ite_eq_left rfl]; grind

/-- **General `1/2` Balance Theorem (`PairwiseOrthObservers k A ↔ Balanced k A`):**
    At EVERY depth `k : Nat` (dimensions `8, 16, 32, 64, ...`), assuming `2` is cancellable
    in `R` (`x + x = 0 → x = 0`), the `2^k` sign-scheduled observers are mutually `90°`
    perpendicular **if and only if** every recursive doubling split divides its squared norm
    equally (`1/2` equilibrium) down to the `8D` octonion blocks.
    Recovery (`tower_state_recovery_all`) holds universally even off this locus; mutual
    perpendicularity holds *precisely* on the recursive `1/2` balance locus. -/
theorem observers_orthogonal_iff_balanced {R : Type} [CommRing R]
    (cancelTwo : ∀ x : R, x + x = 0 → x = 0) (k : Nat) (A : CD R (k + 3)) :
    PairwiseOrthObservers k A ↔ Balanced k A := by
  induction k with
  | zero =>
      constructor
      · intro _; trivial
      · intro _ s t h; cases s; cases t; exact absurd rfl h
  | succ k ih =>
      rcases A with ⟨a, b⟩
      change PairwiseOrthObservers (k + 1) (a, b) ↔
        cdNormSq a = cdNormSq b ∧ Balanced k a ∧ Balanced k b
      rw [← ih a, ← ih b]
      constructor
      · intro h
        have heq := h (.flip false (plainSign k)) (.flip true (plainSign k)) (by intro hf; cases hf)
        rw [mkObserver_dot_flips, ite_eq_right (by decide), cdDot_self, cdDot_self,
            mkObserver_normSq, mkObserver_normSq] at heq
        have hhalves (s t : ObsSign k) (hne : s ≠ t) :
            cdDot (mkObserver s a) (mkObserver t a) = 0 ∧
            cdDot (mkObserver s b) (mkObserver t b) = 0 := by
          have hplus := h (.flip false s) (.flip false t) (by intro he; cases he; exact hne rfl)
          have hminus := h (.flip false s) (.flip true t) (by intro he; cases he)
          rw [mkObserver_dot_flips, ite_eq_left rfl] at hplus
          rw [mkObserver_dot_flips, ite_eq_right (by decide)] at hminus
          constructor <;> apply cancelTwo <;> grind
        exact ⟨by grind, fun s t hn => (hhalves s t hn).1, fun s t hn => (hhalves s t hn).2⟩
      · rintro ⟨heq, ha, hb⟩ s' t' hne
        cases s' with | flip i s =>
        cases t' with | flip j t =>
        rw [mkObserver_dot_flips]
        by_cases hst : s = t
        · subst t
          have hij : i ≠ j := fun he => hne (by rw [he])
          rw [ite_eq_right hij, cdDot_self, cdDot_self,
              mkObserver_normSq, mkObserver_normSq, heq]
          grind
        · rw [ha s t hst, hb s t hst]
          split <;> grind

/-- Explicit linear decoder reconstructing `X` directly from the `2^k` measured readings
    whenever the scale factor `2^k ‖A‖²` is invertible in `R`. -/
def decodeReadings {R : Type} [CommRing R] (k : Nat) (A : CD R (k + 3)) (invScale : R)
    (readings : ObsSign k → CD R (k + 3)) : CD R (k + 3) :=
  cdScale invScale (cdListSum ((allObsSigns k).map fun s =>
    cdMul (cdConj (mkObserver s A)) (readings s)))

/-- **Exact Left-Inverse Recovery (`decodeReadings`):**
    Whenever `invScale * (2^k ‖A‖²) = 1`, `decodeReadings` recovers every `X` identically. -/
theorem decode_readings_exact {R : Type} [CommRing R] (k : Nat)
    (A X : CD R (k + 3)) (invScale : R)
    (hinv : invScale * (pow2R k * cdNormSq A) = 1) :
    decodeReadings k A invScale (fun s => cdMul (mkObserver s A) X) = X := by
  unfold decodeReadings
  rw [tower_state_recovery_all, ← cdScale_mul, hinv, cdScale_one]

/-- Integer scalar cancellation at every Cayley–Dickson level. -/
theorem cdInt_scale_cancel (c : Int) (hc : c ≠ 0) :
    {n : Nat} → (x y : CD Int n) → cdScale c x = cdScale c y → x = y
  | 0, x, y, heq => by
      change c * x = c * y at heq
      have h : c * (x - y) = 0 := by grind
      cases Int.mul_eq_zero.mp h with
      | inl h0 => exact absurd h0 hc
      | inr h0 => exact Int.sub_eq_zero.mp h0
  | _ + 1, (a, b), (x, y), heq => by
      rw [cdScale_pair, cdScale_pair, Prod.mk.injEq] at heq
      exact Prod.ext (cdInt_scale_cancel c hc a x heq.1) (cdInt_scale_cancel c hc b y heq.2)

/-- **Universal Integer Injectivity of `2^k` Readings (Even Without an Integer Reciprocal):**
    For EVERY nonzero integer observer `A ∈ CD Int (k + 3)`, two states `X, Y` that produce
    identical readings across all `2^k` observers must be identically equal (`X = Y`). -/
theorem readings_determine_int_state (k : Nat) (A X Y : CD Int (k + 3))
    (hA : A ≠ cdZero)
    (hsame : ∀ s : ObsSign k, cdMul (mkObserver s A) X = cdMul (mkObserver s A) Y) :
    X = Y := by
  have hp : ∀ j : Nat, (pow2R j : Int) ≠ 0 := by
    intro j; induction j with
    | zero => decide
    | succ m ih => rw [pow2R]; omega
  have hc : (pow2R k : Int) * cdNormSq A ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h1 | h2
    · exact hp k h1
    · exact hA ((cdNormSq_eq_zero_iff_int A).mp h2)
  apply cdInt_scale_cancel _ hc
  rw [← tower_state_recovery_all, ← tower_state_recovery_all]
  simp only [hsame]

def cdIntDecEq : (n : Nat) → DecidableEq (CD Int n)
  | 0     => inferInstanceAs (DecidableEq Int)
  | n + 1 =>
      letI := cdIntDecEq n
      inferInstanceAs (DecidableEq (CD Int n × CD Int n))

private theorem mkObserver_neg : {k : Nat} → (s : ObsSign k) → (a : CD Int (k + 3)) →
    mkObserver s (cdNeg a) = cdNeg (mkObserver s a)
  | 0, .base, _ => rfl
  | k + 1, .flip d s, (a, b) => by
    cases d
    · exact Prod.ext (mkObserver_neg s a) (mkObserver_neg s b)
    · exact Prod.ext (mkObserver_neg s a) (congrArg cdNeg (mkObserver_neg s b))

private def signedPair {n : Nat} (bit : Bool) (a b : CD Int n) : CD Int (n + 1) :=
  (a, if bit then cdNeg b else b)

-- These eight products encode the two outputs z and t that propagate
-- through the doubling. No associativity assumptions are needed.
private def WitnessProducts {n : Nat} (a b x y z t : CD Int n) : Prop :=
  cdConj a = cdNeg a ∧ cdConj b = cdNeg b ∧
  cdConj x = cdNeg x ∧ cdConj y = cdNeg y ∧
  cdMul a x = z ∧ cdMul b y = cdNeg z ∧
  cdMul a y = t ∧ cdMul b x = t ∧
  cdMul x a = cdNeg z ∧ cdMul y b = z ∧
  cdMul y a = cdNeg t ∧ cdMul x b = cdNeg t

private theorem neg_add_self {n : Nat} (x : CD Int n) : cdAdd (cdNeg x) x = cdZero := by
  rw [cdAdd_comm, cdAdd_neg_cancel]

-- A mismatched sign bit cancels both outputs. Once zero, the outputs
-- remain zero through every further doubling, even on matching bits.
set_option maxHeartbeats 800000 in
private theorem witness_products_step {n : Nat} (a b x y z t : CD Int n) (h : WitnessProducts a b x y z t)
    (i j : Bool) :
    ∃ z' t' : CD Int (n + 1),
      WitnessProducts (signedPair i a b) (signedPair (!i) b a) (signedPair j x y) (signedPair (!j) y x) z' t' ∧
      (i ≠ j ∨ (z = cdZero ∧ t = cdZero) → z' = cdZero ∧ t' = cdZero) := by
  obtain ⟨ha, hb, hx, hy, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cdMul (signedPair i a b) (signedPair j x y), cdMul (signedPair i a b) (signedPair (!j) y x), ?_⟩
  cases i <;> cases j <;>
    simp only [signedPair, WitnessProducts, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, cdConj, cdNeg, cdMul, ha, hb, hx, hy, cdConj_neg, cdNeg_neg,
      cdMul_neg_left, cdMul_neg_right, h1, h2, h3, h4, h5, h6, h7, h8, cdSub_eq_add_neg,
      cdNeg_add, cdAdd_neg_cancel, neg_add_self, cdZero, cdNeg_zero, Prod.mk.injEq] <;>
    simp_all [cdAdd_zero_left, cdNeg_zero]

private theorem mkObserver_signed_pair {k : Nat} (i : Bool) (s : ObsSign k) (a b : CD Int (k + 3)) :
    mkObserver (.flip i s) (a, b) = signedPair i (mkObserver s a) (mkObserver s b) ∧
    mkObserver (.flip i s) (b, cdNeg a) = signedPair (!i) (mkObserver s b) (mkObserver s a) := by
  cases i
  · exact ⟨rfl, Prod.ext rfl (mkObserver_neg s a)⟩
  · exact ⟨rfl, Prod.ext rfl ((congrArg cdNeg (mkObserver_neg s a)).trans (cdNeg_neg _))⟩

-- The reference pair a, b is chosen before the target sign s. Only the
-- state pair x, y depends on which reading we want to isolate.
private theorem isolated_reading_witnesses (k : Nat) :
    ∃ a b : CD Int (k + 3), a ≠ cdZero ∧ ∀ s : ObsSign k,
      ∃ x y : CD Int (k + 3), x ≠ cdZero ∧ ∀ r : ObsSign k,
        ∃ z t : CD Int (k + 3), WitnessProducts (mkObserver r a) (mkObserver r b) x y z t ∧
          (r ≠ s → z = cdZero ∧ t = cdZero) := by
  induction k with
  | zero =>
    refine ⟨o1, cdNeg o5, by decide, ?_⟩
    intro s
    cases s
    refine ⟨o2, cdNeg o6, by decide, ?_⟩
    intro r
    cases r
    refine ⟨o3, o7, ?_, fun h => (h rfl).elim⟩
    letI := cdIntDecEq 3
    unfold WitnessProducts
    decide
  | succ k ih =>
    obtain ⟨a, b, ha, hh⟩ := ih
    refine ⟨(a, b), (b, cdNeg a), fun h => ha (congrArg Prod.fst h), ?_⟩
    intro sig; cases sig; rename_i j s
    obtain ⟨x, y, hx, h⟩ := hh s
    refine ⟨signedPair j x y, signedPair (!j) y x, fun hn => hx (congrArg Prod.fst hn), ?_⟩
    intro obs; cases obs; rename_i i r
    obtain ⟨z, t, ht, hz⟩ := h r
    obtain ⟨z', t', ht', hz'⟩ := witness_products_step _ _ _ _ _ _ ht i j
    refine ⟨z', t', ?_, ?_⟩
    · rw [(mkObserver_signed_pair i r a b).1, (mkObserver_signed_pair i r a b).2]
      exact ht'
    · intro hd
      apply hz'
      by_cases he : i = j
      · subst i
        exact .inr (hz (fun h => hd (by rw [h])))
      · exact .inl he

/-- **Worst-case necessity of every scheduled view.** In dimension `8 · 2^k`,
    there is a single nonzero integer reference `A` such that for each sign
    schedule `s`, some nonzero state is visible only to `s`. Omitting any one
    reading therefore makes that state indistinguishable from zero.
    Together with `readings_determine_int_state`, this gives the sharp
    worst-case count for subsets of this sign family. -/
theorem worst_case_every_sign_necessary (k : Nat) :
    ∃ A : CD Int (k + 3), A ≠ cdZero ∧ ∀ s : ObsSign k,
      ∃ X : CD Int (k + 3), X ≠ cdZero ∧ cdMul (mkObserver s A) X ≠ cdZero ∧
        ∀ r : ObsSign k, r ≠ s → cdMul (mkObserver r A) X = cdZero := by
  obtain ⟨a, _, ha, h⟩ := isolated_reading_witnesses k
  refine ⟨a, ha, ?_⟩
  intro s
  obtain ⟨x, _, hx, hh⟩ := h s
  have blind : ∀ r : ObsSign k, r ≠ s → cdMul (mkObserver r a) x = cdZero := by
    intro r hr
    obtain ⟨z, t, hz, hzero⟩ := hh r
    obtain ⟨_, _, _, _, hprod, _⟩ := hz
    exact hprod.trans (hzero hr).1
  -- If the target reading also vanished, full recovery would force x = 0.
  refine ⟨x, hx, ?_, blind⟩
  intro hs
  apply hx
  apply readings_determine_int_state k a _ _ ha
  intro r
  rw [cdMul_zero_right]
  by_cases he : r = s
  · exact he.symm ▸ hs
  · exact blind r he

/-- **32D Non-Orthogonal Exact Recovery Witness:**
    Taking `A = (sedWitnessA, 2•sedWitnessA) ∈ CD Int 5` (unbalanced: `‖a‖² = 2 ≠ 8 = ‖b‖²`),
    `A` is a nonzero zero divisor (`A * (sedWitnessX, 0) = 0`), two of its scheduled observers
    are NOT perpendicular (`dot = -6 ≠ 0`), yet the 4-observer recovery sum STILL reconstructs
    every state `Z` identically (`40 • Z`). -/
theorem pathion_nonorthogonal_recovery_witness (Z : CD Int 5) :
    let probe : CD Int 5 := (sedWitnessA, cdScale 2 sedWitnessA)
    let hidden : CD Int 5 := (sedWitnessX, cdZero)
    probe ≠ (cdZero : CD Int 5) ∧
    hidden ≠ (cdZero : CD Int 5) ∧
    cdMul probe hidden = (cdZero : CD Int 5) ∧
    cdDot (mkObserver (.flip false (.flip false .base)) probe)
          (mkObserver (.flip true  (.flip false .base)) probe) = -6 ∧
    cdListSum ((allObsSigns 2).map fun s =>
      cdMul (cdConj (mkObserver s probe)) (cdMul (mkObserver s probe) Z)) = cdScale 40 Z := by
  letI := cdIntDecEq 5
  dsimp only
  have h1 : ((sedWitnessA, cdScale 2 sedWitnessA) : CD Int 5) ≠ (cdZero : CD Int 5) := by decide
  have h2 : ((sedWitnessX, cdZero) : CD Int 5) ≠ (cdZero : CD Int 5) := by decide
  have h3 : cdMul (n := 5) (sedWitnessA, cdScale 2 sedWitnessA) (sedWitnessX, cdZero) = (cdZero : CD Int 5) := by decide
  have h4 : cdDot (mkObserver (.flip false (.flip false .base)) (sedWitnessA, cdScale 2 sedWitnessA))
                  (mkObserver (.flip true  (.flip false .base)) (sedWitnessA, cdScale 2 sedWitnessA)) = (-6 : Int) := by decide
  have hnorm : cdNormSq (n := 5) (sedWitnessA, cdScale 2 sedWitnessA) = (10 : Int) := by decide
  have h5 : cdListSum ((allObsSigns 2).map fun s =>
      cdMul (cdConj (mkObserver s (sedWitnessA, cdScale 2 sedWitnessA)))
            (cdMul (mkObserver s (sedWitnessA, cdScale 2 sedWitnessA)) Z)) = cdScale 40 Z := by
    rw [tower_state_recovery_all, hnorm]; rfl
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## 5. Quadratic Orthogonality (`2 ↔ 1/2`) & Scale Invariance -/

theorem cdNormSq_add_eq {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNormSq (cdAdd x y) = cdNormSq x + 2 * cdDot x y + cdNormSq y
  | 0, x, y => by simp only [cdNormSq, cdAdd, cdDot]; grind
  | _ + 1, (a, b), (c, d) => by
      have h1 := cdNormSq_add_eq a c
      have h2 := cdNormSq_add_eq b d
      simp only [cdNormSq, cdAdd, cdDot] at *; grind

theorem cdDot_listSum_right {R : Type} [CommRing R] {n : Nat} (v : CD R n) :
    (l : List (CD R n)) → cdDot v (cdListSum l) = ringSum (l.map (cdDot v))
  | [] => by
      have h0 : ∀ {m : Nat} (w : CD R m), cdDot w cdZero = 0 := by
        intro m; induction m with
        | zero => intro w; simp only [cdDot, cdZero]; grind
        | succ m ih => intro (a, b); simp only [cdDot, cdZero, ih]; grind
      simp only [cdListSum, List.map_nil, ringSum, h0]
  | x :: xs => by
      have hadd : ∀ {m : Nat} (a b c : CD R m),
          cdDot a (cdAdd b c) = cdDot a b + cdDot a c := by
        intro m; induction m with
        | zero => intro a b c; simp only [cdDot, cdAdd]; grind
        | succ m ih =>
            intro (a1, a2) (b1, b2) (c1, c2)
            simp only [cdDot, cdAdd, ih]; grind
      simp only [cdListSum, List.map_cons, ringSum, hadd, cdDot_listSum_right v xs]

def PairwiseOrth {R : Type} [CommRing R] {n : Nat} : List (CD R n) → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, cdDot x y = 0) ∧ PairwiseOrth xs

/-- **Pythagorean Orthogonal Superposition Law:**
    Any finite superposition of pairwise orthogonal states adds strictly in squared norm:
    `‖∑ v_k‖² = ∑ ‖v_k‖²`. -/
theorem pythagorean_orthogonal_sum {R : Type} [CommRing R] {n : Nat} :
    (l : List (CD R n)) → PairwiseOrth l →
      cdNormSq (cdListSum l) = ringSum (l.map cdNormSq)
  | [], _ => by simp only [cdListSum, cdNormSq_zero, List.map_nil, ringSum]
  | x :: xs, ⟨hdot, htail⟩ => by
      simp only [cdListSum, List.map_cons, ringSum]
      rw [cdNormSq_add_eq, pythagorean_orthogonal_sum xs htail, cdDot_listSum_right]
      have hzero : ringSum (xs.map (cdDot x)) = 0 := by
        clear htail
        induction xs with
        | nil => rfl
        | cons y ys ih =>
            simp only [List.map_cons, ringSum]
            have hy : cdDot x y = 0 := hdot y (List.Mem.head ys)
            have hys : ringSum (ys.map (cdDot x)) = 0 :=
              ih (fun z hz => hdot z (List.Mem.tail y hz))
            rw [hy, hys]; grind
      rw [hzero]; grind

/-- **Quadratic Scale-Invariance `2 ↔ 1/2` Law:**
    Preserving `‖s • v‖² = λ * ‖v‖²` for nonzero `v` holds **if and only if `s² = λ`**. -/
theorem quadratic_scale_invariance_half_law {n : Nat} (v : CD Int n) (hv : v ≠ cdZero) (s lam : Int) :
    cdNormSq (cdScale s v) = lam * cdNormSq v ↔ s * s = lam := by
  have hsc : ∀ {m : Nat} (c : Int) (w : CD Int m),
      cdNormSq (cdScale c w) = (c * c) * cdNormSq w := by
    intro m c; induction m with
    | zero => intro w; simp only [cdNormSq, cdScale]; grind
    | succ m ih => intro (a, b); simp only [cdNormSq, cdScale, ih]; grind
  rw [hsc]
  have hvn : cdNormSq v ≠ 0 := fun h => hv ((cdNormSq_eq_zero_iff_int v).mp h)
  constructor
  · intro h
    have hfac : (s * s - lam) * cdNormSq v = 0 := by grind
    cases Int.mul_eq_zero.mp hfac with
    | inl h0 => omega
    | inr h0 => exact absurd h0 hvn
  · intro h; rw [h]

/-- **Critical Line ⟺ Unit-Circle `S¹` Cayley Closure (Algebraic Core of Li's Criterion):**
    Over ANY commutative ring `R`, `|(σ - 1) + iγ|² = |σ + iγ|²` (i.e. the Cayley/Möbius
    image `w(ρ) = 1 - 1/ρ` lies on the closed unit circle `S¹`, `|w(ρ)|² = 1`) holds
    **if and only if** `2σ = 1` (`Re(ρ) = 1/2`). -/
theorem critical_line_iff_cayley_unit_circle {R : Type} [CommRing R] (σ γ : R) :
    (σ - 1) * (σ - 1) + γ * γ = σ * σ + γ * γ ↔ 2 * σ = 1 := by
  constructor <;> intro h <;> grind

/-! ## 6. The Unified Tower-Wide Noise & Folding Theorem (`S¹ → S³ → S⁷ → S¹⁵ → CD R (k + 3)`)

The Noise Theorem and Hyperdimensional Folding are **one single preservation law** running
continuously up the entire Cayley–Dickson tower:
- Below the Hurwitz ceiling (`S¹, S³, S⁷`, `k = 0`, `2^0 = 1` view): a single view preserves
  exact discrepancy `‖g - g'‖²` identically (gaining order swaps at `S³` and grouping/context
  distinctions at `S⁷`).
- Past the Hurwitz ceiling (`16D, 32D, 64D, ...`, `n = k + 3`): single-view isometry breaks on
  zero divisors (`A · Δ = 0`), and **folding (`2^k` Hadamard sign-flipped views + Any-Block
  octonionic fold-back)** IS the exact continuation of the Noise Theorem across all dimensions. -/

/-- **The `S¹` Noise Theorem — Exact Propagation on the Minimal Loop (`2D`, 1 view):**
    Replacing a step `g` by `g'` inside any unit-`S¹` chain `(L · g) · R` preserves the exact
    squared Euclidean discrepancy (`‖(L g) R - (L g') R‖² = ‖g - g'‖²`), while `ab = ba` hides swaps. -/
theorem noise_exact_propagation_s1 {R : Type} [CommRing R]
    (L R_suf g g' : CD R 1) (hL : cdNormSq L = 1) (hR : cdNormSq R_suf = 1) :
    cdNormSq (cdSub (cdMul (cdMul L g) R_suf) (cdMul (cdMul L g') R_suf)) =
      cdNormSq (cdSub g g') := by
  rw [← cdMul_sub_left, ← cdMul_sub_right, cd1_normSq_mul, cd1_normSq_mul, hL, hR]
  grind

/-- **The `S³` Noise Theorem — Exact Propagation Across Ordered Sequences (`4D`, 1 view, `F19`):**
    Replacing a single step `g` by `g'` inside any unit-quaternion sequence `L · g · R`
    (of arbitrary length before `L` and after `R`) preserves the exact squared Euclidean
    discrepancy: `‖(L g) R - (L g') R‖² = ‖g - g'‖²`. -/
theorem noise_exact_propagation_s3 {R : Type} [CommRing R]
    (L R_suf g g' : CD R 2) (hL : cdNormSq L = 1) (hR : cdNormSq R_suf = 1) :
    cdNormSq (cdSub (cdMul (cdMul L g) R_suf) (cdMul (cdMul L g') R_suf)) =
      cdNormSq (cdSub g g') := by
  rw [← cdMul_sub_left, ← cdMul_sub_right, cd2_normSq_mul, cd2_normSq_mul, hL, hR]
  grind

/-- **Exact Single-Step Prefix Recovery on `S³`:**
    Given any unit prefix `P` (`‖P‖² = 1`) and next product `P · g`, left-multiplying by `P̄`
    recovers the exact step `g` identically. -/
theorem noise_single_step_recovery_s3 {R : Type} [CommRing R]
    (P g : CD R 2) (hP : cdNormSq P = 1) :
    cdMul (cdConj P) (cdMul P g) = g := by
  rw [← cd2_assoc, (cd_mul_conj_self P).2, hP, cdScale_one, cdMul_one_left]

/-- **Swap Trace Invariance on `S³` (`F20`):**
    Exchanging two factors `a, b ∈ CD R 2` leaves the real part of their product unchanged
    (`Re(ab) = Re(ba)`), so the discrepancy `ab - ba` is purely imaginary (`Re = 0`). -/
theorem noise_swap_preserves_re_s3 {R : Type} [CommRing R] (a b : CD R 2) :
    cdRe (cdMul a b) = cdRe (cdMul b a) := by
  rcases a with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases b with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  simp only [cdRe, cdMul, cdConj, cdNeg, cdSub, cdAdd]; grind

/-- **Unit Edit Trace Identity on `S³` (`F20`):**
    For any unit quaternion `g` (`‖g‖² = 1`), the squared discrepancy from identity equals
    `‖g - 1‖² = 2 (1 - Re g)`, separating an insertion/deletion (`Re ≠ 0`, `T = ±D`) from a swap (`T = 0`). -/
theorem noise_unit_edit_trace_s3 {R : Type} [CommRing R] (g : CD R 2) (hg : cdNormSq g = 1) :
    cdNormSq (cdSub g cdOne) = 2 * (1 - cdRe g) := by
  rcases g with ⟨⟨g0, g1⟩, ⟨g2, g3⟩⟩
  simp only [cdNormSq, cdSub, cdOne, cdZero, cdRe] at hg ⊢; grind

/-- **The `S⁷` Noise Theorem — Exact Propagation for BOTH Groupings (`8D`, Hurwitz Ceiling, 1 view):**
    Even though `S⁷` is non-associative (`(L g) R ≠ L (g R)`), a single unit view preserves the exact
    squared discrepancy `‖g - g'‖²` identically under **both** parenthesizations — while re-grouping
    itself becomes a detectable distinction. -/
theorem noise_exact_propagation_s7 {R : Type} [CommRing R]
    (L R_suf g g' : CD R 3) (hL : cdNormSq L = 1) (hR : cdNormSq R_suf = 1) :
    cdNormSq (cdSub (cdMul (cdMul L g) R_suf) (cdMul (cdMul L g') R_suf)) =
      cdNormSq (cdSub g g') ∧
    cdNormSq (cdSub (cdMul L (cdMul g R_suf)) (cdMul L (cdMul g' R_suf))) =
      cdNormSq (cdSub g g') := by
  constructor
  · rw [← cdMul_sub_left, ← cdMul_sub_right, cd3_normSq_mul, cd3_normSq_mul, hL, hR]; grind
  · rw [← cdMul_sub_right, ← cdMul_sub_left, cd3_normSq_mul, cd3_normSq_mul, hL, hR]; grind

/-- **Exact Two-Sided Single-Step Recovery on `S⁷` (Octonion Alternativity):**
    Even without associativity, any unit octonion prefix or suffix `P` (`‖P‖² = 1`) cleanly
    inverts from either side (`P̄ · (P · g) = g` and `(g · P) · P̄ = g`). -/
theorem noise_single_step_recovery_s7 {R : Type} [CommRing R]
    (P g : CD R 3) (hP : cdNormSq P = 1) :
    cdMul (cdConj P) (cdMul P g) = g ∧ cdMul (cdMul g P) (cdConj P) = g := by
  rw [cd3_conj_mul_left, cd3_mul_conj_right, hP, cdScale_one]
  exact ⟨rfl, rfl⟩

/-- **Tower-Wide Noise Propagation Theorem (ALL `k : Nat`, `8D, 16D, 32D, 64D, ...`):**
    Past `8D`, a single reference `A` can be blind to a perturbation `Δ = X - X'` (`A · Δ = 0`).
    Yet across the `2^k` Hadamard sign-flipped twins `{O_s(A)}`, the summed squared discrepancy
    preserves `‖X - X'‖²` **identically** with zero decay and zero blind spots:
      `∑_s ‖O_s(A) X - O_s(A) X'‖² = 2^k ‖A‖² ‖X - X'‖²`. -/
theorem hyperdim_noise_propagation_all {R : Type} [CommRing R] (k : Nat)
    (A X X' : CD R (k + 3)) :
    ringSum ((allObsSigns k).map fun s =>
      cdNormSq (cdSub (cdMul (mkObserver s A) X) (cdMul (mkObserver s A) X'))) =
      pow2R k * (cdNormSq A * cdNormSq (cdSub X X')) := by
  have hsub : ∀ s : ObsSign k,
      cdSub (cdMul (mkObserver s A) X) (cdMul (mkObserver s A) X') =
      cdMul (mkObserver s A) (cdSub X X') := fun s => (cdMul_sub_right _ X X').symm
  simp only [hsub]
  exact (tower_norm_conservation_all k A (cdSub X X')).1

private theorem ringSum_swap {R : Type} [CommRing R] {α β : Type}
    (l1 : List α) (l2 : List β) (f : α → β → R) :
    ringSum (l1.map fun a => ringSum (l2.map fun b => f a b)) =
      ringSum (l2.map fun b => ringSum (l1.map fun a => f a b)) := by
  induction l1 with
  | nil =>
      simp only [List.map_nil, ringSum]
      induction l2 with
      | nil => rfl
      | cons _ bs ih2 => simp only [List.map_cons, ringSum, ← ih2]; grind
  | cons a as ih =>
      simp only [List.map_cons, ringSum, ih, ringSum_add]

/-- **Tower-Wide Two-Sided Chain Noise Theorem = Hyperdimensional Folding (ALL `k : Nat`, `8D → ∞`):**
    Unifies the Noise Theorem and Hyperdimensional Folding into one exact identity for **both**
    parenthesizations `(L · g) · R` and `L · (g · R)` across every dimension `2^{k+3}`:
      `∑_{s1} ∑_{s2} ‖(O_{s1}(L) g) O_{s2}(R) - (O_{s1}(L) g') O_{s2}(R)‖² = (2^k)² ‖L‖² ‖R‖² ‖g - g'‖²`
      `∑_{s1} ∑_{s2} ‖O_{s1}(L) (g O_{s2}(R)) - O_{s1}(L) (g' O_{s2}(R))‖² = (2^k)² ‖L‖² ‖R‖² ‖g - g'‖²`.
    At `k = 0`, unit references give `noise_exact_propagation_s7`. For `k ≥ 1`, the `2^k` signs
    on each side give `4^k` pairs. The identity holds even when both references are zero divisors. -/
theorem noise_chain_propagation_all {R : Type} [CommRing R] (k : Nat)
    (L R_suf g g' : CD R (k + 3)) :
    ringSum ((allObsSigns k).map fun s1 =>
      ringSum ((allObsSigns k).map fun s2 =>
        cdNormSq (cdSub (cdMul (cdMul (mkObserver s1 L) g) (mkObserver s2 R_suf))
                        (cdMul (cdMul (mkObserver s1 L) g') (mkObserver s2 R_suf))))) =
      (pow2R k * pow2R k) * (cdNormSq L * cdNormSq R_suf * cdNormSq (cdSub g g')) ∧
    ringSum ((allObsSigns k).map fun s1 =>
      ringSum ((allObsSigns k).map fun s2 =>
        cdNormSq (cdSub (cdMul (mkObserver s1 L) (cdMul g (mkObserver s2 R_suf)))
                        (cdMul (mkObserver s1 L) (cdMul g' (mkObserver s2 R_suf)))))) =
      (pow2R k * pow2R k) * (cdNormSq L * cdNormSq R_suf * cdNormSq (cdSub g g')) := by
  constructor
  · have hinner : ∀ s1 : ObsSign k,
        ringSum ((allObsSigns k).map fun s2 =>
          cdNormSq (cdSub (cdMul (cdMul (mkObserver s1 L) g) (mkObserver s2 R_suf))
                          (cdMul (cdMul (mkObserver s1 L) g') (mkObserver s2 R_suf)))) =
        (pow2R k * cdNormSq R_suf) * cdNormSq (cdMul (mkObserver s1 L) (cdSub g g')) := by
      intro s1
      have hsub : ∀ s2 : ObsSign k,
          cdSub (cdMul (cdMul (mkObserver s1 L) g) (mkObserver s2 R_suf))
                (cdMul (cdMul (mkObserver s1 L) g') (mkObserver s2 R_suf)) =
          cdMul (cdMul (mkObserver s1 L) (cdSub g g')) (mkObserver s2 R_suf) := fun s2 => by
        rw [← cdMul_sub_left, ← cdMul_sub_right]
      simp only [hsub]
      rw [(tower_norm_conservation_all k R_suf (cdMul (mkObserver s1 L) (cdSub g g'))).2]
      grind
    simp only [hinner]
    rw [ringSum_scale, (tower_norm_conservation_all k L (cdSub g g')).1]
    grind
  · rw [ringSum_swap]
    have hinner : ∀ s2 : ObsSign k,
        ringSum ((allObsSigns k).map fun s1 =>
          cdNormSq (cdSub (cdMul (mkObserver s1 L) (cdMul g (mkObserver s2 R_suf)))
                          (cdMul (mkObserver s1 L) (cdMul g' (mkObserver s2 R_suf))))) =
        (pow2R k * cdNormSq L) * cdNormSq (cdMul (cdSub g g') (mkObserver s2 R_suf)) := by
      intro s2
      have hsub : ∀ s1 : ObsSign k,
          cdSub (cdMul (mkObserver s1 L) (cdMul g (mkObserver s2 R_suf)))
                (cdMul (mkObserver s1 L) (cdMul g' (mkObserver s2 R_suf))) =
          cdMul (mkObserver s1 L) (cdMul (cdSub g g') (mkObserver s2 R_suf)) := fun s1 => by
        rw [← cdMul_sub_right, ← cdMul_sub_left]
      simp only [hsub]
      rw [(tower_norm_conservation_all k L (cdMul (cdSub g g') (mkObserver s2 R_suf))).1]
      grind
    simp only [hinner]
    rw [ringSum_scale, (tower_norm_conservation_all k R_suf (cdSub g g')).2]
    grind

/-- In 16D every sign pair is necessary for a two-sided schedule fixed before
    choosing the references. For any omitted pair `(i,j)`, choose `L,R` so that
    only this pair sees the nonzero change `X`, under either grouping. -/
theorem every_sign_pair_necessary_16d (i j : Bool) :
    ∃ L R X Y : CD Int 4, X ≠ cdZero ∧ Y ≠ cdZero ∧ ∀ s t : Bool,
      let l := mkObserver (.flip s .base) L
      let r := mkObserver (.flip t .base) R
      let out := if s = i ∧ t = j then Y else cdZero
      cdMul (cdMul l X) r = out ∧ cdMul l (cdMul X r) = out := by
  letI := cdIntDecEq 4
  -- The unflipped witness kills X. Pre-flip each reference so only its target sign sees X.
  let ref := fun b : Bool => mkObserver (.flip (!b) .base) (sedWitnessA : CD Int 4)
  refine ⟨ref i, ref j, sedWitnessX, cdScale 4 sedWitnessX, by decide, by decide, ?_⟩
  intro s t
  cases i <;> cases j <;> cases s <;> cases t <;> decide

/-- Walsh–Hadamard sign weight `χ_s(j) ∈ {+1, -1}` pairing observer schedule `s` with block address `j`. -/
def hadamardWeight {R : Type} [CommRing R] : {k : Nat} → ObsSign k → ObsSign k → R
  | 0,     .base,        .base        => 1
  | _ + 1, .flip sb sr,  .flip jb jr  =>
      (if sb && jb then (-1 : R) else 1) * hadamardWeight sr jr

/-- Extract the `j`-th `8D` octonionic block from any element of `CD R (k + 3)`. -/
def cdGetBlock {R : Type} [CommRing R] : {k : Nat} → ObsSign k → CD R (k + 3) → CD R 3
  | 0,     .base,          a      => a
  | _ + 1, .flip false jr, (a, _) => cdGetBlock jr a
  | _ + 1, .flip true  jr, (_, b) => cdGetBlock jr b

/-- Embed an `8D` octonion `a` into the `j`-th block slot of `CD R (k + 3)` (zero elsewhere). -/
def cdEmbedBlock {R : Type} [CommRing R] : {k : Nat} → ObsSign k → CD R 3 → CD R (k + 3)
  | 0,     .base,          a => a
  | _ + 1, .flip false jr, a => (cdEmbedBlock jr a, cdZero)
  | _ + 1, .flip true  jr, a => (cdZero, cdEmbedBlock jr a)

theorem cdListSum_mul_right {R : Type} [CommRing R] {n : Nat}
    (l : List (CD R n)) (X : CD R n) :
    cdMul (cdListSum l) X = cdListSum (l.map fun u => cdMul u X) := by
  induction l with
  | nil => exact cdMul_zero_left X
  | cons u us ih =>
      simp only [cdListSum, List.map_cons, cdMul_add_left, ih]

/-- **Hadamard Folding of the `2^k` Observers onto Any Single `8D` Block (ALL `k : Nat`):**
    Weighting the `2^k` sign-flipped observers by `χ_s(j)` cancels every other octonionic block
    and isolates `2^k • E_j(a_j)`. -/
theorem hadamard_fold_observer_to_block {R : Type} [CommRing R] :
    (k : Nat) → (j : ObsSign k) → (A : CD R (k + 3)) →
    cdListSum ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (mkObserver s A)) =
      cdScale (pow2R k) (cdEmbedBlock j (cdGetBlock j A))
  | 0, .base, A => by
      simp only [allObsSigns, List.map_cons, List.map_nil, cdListSum, hadamardWeight,
                 mkObserver, pow2R, cdEmbedBlock, cdGetBlock, cdAdd_zero_right]
  | k + 1, .flip false jr, (a, b) => by
      rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
      have hpair : ∀ sr : ObsSign k,
          cdAdd (cdScale (hadamardWeight (.flip false sr) (.flip false jr))
                         (mkObserver (.flip false sr) (a, b)))
                (cdScale (hadamardWeight (.flip true sr) (.flip false jr))
                         (mkObserver (.flip true sr) (a, b))) =
            ((cdScale (2 : R) (cdScale (hadamardWeight sr jr) (mkObserver sr a)),
              cdZero) : CD R ((k + 3) + 1)) := by
        intro sr
        simp only [hadamardWeight, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr := by grind
        rw [h1]
        change (cdAdd (cdScale (hadamardWeight sr jr) (mkObserver sr a))
                      (cdScale (hadamardWeight sr jr) (mkObserver sr a)),
                cdAdd (cdScale (hadamardWeight sr jr) (mkObserver sr b))
                      (cdScale (hadamardWeight sr jr) (cdNeg (mkObserver sr b)))) = _
        rw [cdScale_neg, cdScale_two, cdAdd_neg_cancel]
      simp only [Function.comp_def, hpair]
      rw [cdListSum_pair, cdListSum_scale, hadamard_fold_observer_to_block k jr a]
      have h0 : cdListSum ((allObsSigns k).map fun _ => (cdZero : CD R (k + 3))) = cdZero := by
        induction (allObsSigns k) with
        | nil => rfl
        | cons _ xs ih => simp only [List.map_cons, cdListSum, cdAdd_zero_left, ih]
      rw [h0, ← cdScale_mul]
      change (cdScale (2 * pow2R k) (cdEmbedBlock jr (cdGetBlock jr a)), cdZero) =
             (cdScale (2 * pow2R k) (cdEmbedBlock jr (cdGetBlock jr a)),
              cdScale (2 * pow2R k) cdZero)
      rw [cdScale_cdZero]
  | k + 1, .flip true jr, (a, b) => by
      rw [allObsSigns, List.map_append, cdListSum_append, List.map_map, List.map_map, ← cdListSum_add]
      have hpair : ∀ sr : ObsSign k,
          cdAdd (cdScale (hadamardWeight (.flip false sr) (.flip true jr))
                         (mkObserver (.flip false sr) (a, b)))
                (cdScale (hadamardWeight (.flip true sr) (.flip true jr))
                         (mkObserver (.flip true sr) (a, b))) =
            ((cdZero,
              cdScale (2 : R) (cdScale (hadamardWeight sr jr) (mkObserver sr b))) : CD R ((k + 3) + 1)) := by
        intro sr
        simp only [hadamardWeight, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have h1 : (1 : R) * hadamardWeight sr jr = hadamardWeight sr jr := by grind
        have hm1 : (-1 : R) * hadamardWeight sr jr = -hadamardWeight sr jr := by grind
        have hneg : ∀ {m : Nat} (c : R) (x : CD R m), cdScale (-c) x = cdNeg (cdScale c x) := by
          intro m c x
          have h0 : cdAdd (cdScale c x) (cdScale (-c) x) = cdZero := by
            rw [← cdScale_add_left]
            have hz : c + -c = (0 : R) := by grind
            rw [hz, cdScale_zero]
          have h1' := congrArg (cdAdd (cdNeg (cdScale c x))) h0
          rw [← cdAdd_assoc, cdAdd_comm (cdNeg (cdScale c x)) (cdScale c x),
              cdAdd_neg_cancel, cdAdd_zero_left, cdAdd_zero_right] at h1'
          exact h1'
        rw [h1, hm1]
        change (cdAdd (cdScale (hadamardWeight sr jr) (mkObserver sr a))
                      (cdScale (-hadamardWeight sr jr) (mkObserver sr a)),
                cdAdd (cdScale (hadamardWeight sr jr) (mkObserver sr b))
                      (cdScale (-hadamardWeight sr jr) (cdNeg (mkObserver sr b)))) = _
        rw [hneg, hneg, cdScale_neg, cdNeg_neg, cdAdd_neg_cancel, cdScale_two]
      simp only [Function.comp_def, hpair]
      rw [cdListSum_pair, cdListSum_scale, hadamard_fold_observer_to_block k jr b]
      have h0 : cdListSum ((allObsSigns k).map fun _ => (cdZero : CD R (k + 3))) = cdZero := by
        induction (allObsSigns k) with
        | nil => rfl
        | cons _ xs ih => simp only [List.map_cons, cdListSum, cdAdd_zero_left, ih]
      rw [h0, ← cdScale_mul]
      change (cdZero, cdScale (2 * pow2R k) (cdEmbedBlock jr (cdGetBlock jr b))) =
             (cdScale (2 * pow2R k) cdZero,
              cdScale (2 * pow2R k) (cdEmbedBlock jr (cdGetBlock jr b)))
      rw [cdScale_cdZero]

/-- **Any-Block Hadamard Collapse of the `2^k` Readings (ALL `k : Nat`, ANY Block `j`):**
    Weighting the `2^k` raw readings `Y_s = O_s(A) · X` by `χ_s(j)` collapses them directly onto
    the single `8D` octonionic block `a_j`:
      `∑_s χ_s(j) • (O_s(A) · X) = 2^k • (E_j(a_j) · X)`. -/
theorem any_block_hadamard_collapse {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A X : CD R (k + 3)) :
    cdListSum ((allObsSigns k).map fun s =>
      cdScale (hadamardWeight s j) (cdMul (mkObserver s A) X)) =
      cdScale (pow2R k) (cdMul (cdEmbedBlock j (cdGetBlock j A)) X) := by
  have h1 : ∀ s : ObsSign k,
      cdScale (hadamardWeight s j) (cdMul (mkObserver s A) X) =
      cdMul (cdScale (hadamardWeight s j) (mkObserver s A)) X :=
    fun s => (cdMul_scale_left _ _ _).symm
  have hmap :
      ((allObsSigns k).map fun s => cdMul (cdScale (hadamardWeight s j) (mkObserver s A)) X) =
      ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (mkObserver s A)).map
        (fun u => cdMul u X) := by
    rw [List.map_map]; rfl
  simp only [h1]
  rw [hmap, ← cdListSum_mul_right, hadamard_fold_observer_to_block, cdMul_scale_left]

private theorem step_embed_cancel_left {R : Type} [CommRing R] {n : Nat}
    (e x y : CD R n) (c : R)
    (hx1 : cdMul (cdConj e) (cdMul e x) = cdScale c x)
    (hx2 : cdMul e (cdMul (cdConj e) x) = cdScale c x)
    (hx3 : cdMul (cdMul x e) (cdConj e) = cdScale c x)
    (hx4 : cdMul (cdMul x (cdConj e)) e = cdScale c x)
    (hy3 : cdMul (cdMul y e) (cdConj e) = cdScale c y)
    (hy4 : cdMul (cdMul y (cdConj e)) e = cdScale c y) :
    let E : CD R (n + 1) := (e, cdZero)
    cdMul (cdConj E) (cdMul E (x, y)) = cdScale c (x, y) ∧
    cdMul E (cdMul (cdConj E) (x, y)) = cdScale c (x, y) ∧
    cdMul (cdMul (x, y) E) (cdConj E) = cdScale c (x, y) ∧
    cdMul (cdMul (x, y) (cdConj E)) E = cdScale c (x, y) := by
  dsimp only
  simp only [cdConj_pair, cdNeg_zero, cdMul_pair, cdScale_pair, cdConj_zero,
             cdConj_involutive, cdMul_zero_left, cdMul_zero_right, cdSub_zero_right,
             cdAdd_zero_right, cdAdd_zero_left, Prod.mk.injEq]
  exact ⟨⟨hx1, hy3⟩, ⟨hx2, hy4⟩, ⟨hx3, hy4⟩, ⟨hx4, hy3⟩⟩

private theorem step_embed_cancel_right {R : Type} [CommRing R] {n : Nat}
    (e x y : CD R n) (c : R)
    (hx1 : cdMul (cdConj e) (cdMul e x) = cdScale c x)
    (hx4 : cdMul (cdMul x (cdConj e)) e = cdScale c x)
    (hy2 : cdMul e (cdMul (cdConj e) y) = cdScale c y) :
    let E : CD R (n + 1) := (cdZero, e)
    cdMul (cdConj E) (cdMul E (x, y)) = cdScale c (x, y) ∧
    cdMul E (cdMul (cdConj E) (x, y)) = cdScale c (x, y) ∧
    cdMul (cdMul (x, y) E) (cdConj E) = cdScale c (x, y) ∧
    cdMul (cdMul (x, y) (cdConj E)) E = cdScale c (x, y) := by
  dsimp only
  simp only [cdConj_pair, cdConj_zero, cdNeg_zero, cdMul_pair, cdScale_pair,
             cdMul_zero_left, cdMul_zero_right, cdSub_eq_add_neg, cdAdd_zero_left,
             cdAdd_zero_right, cdMul_neg_left, cdMul_neg_right,
             cdConj_neg, cdConj_mul, cdConj_involutive, cdNeg_neg, Prod.mk.injEq]
  exact ⟨⟨hx4, hy2⟩, ⟨hx4, hy2⟩, ⟨hx1, hy2⟩, ⟨hx1, hy2⟩⟩

/-- **Single-Octonion-Block Alternativity Cancellation Across ALL Dimensions `2^{k+3}`:**
    Even though `CD R (k + 3)` is NOT alternative for `k ≥ 1`, any element supported in a single
    `8D` octonionic block `E_j(a)` obeys exact left and right conjugate cancellation on EVERY
    state `X ∈ CD R (k + 3)` — proved solely from octonion alternativity at `k = 0`. -/
theorem embedBlock_alternativity_cancel {R : Type} [CommRing R] :
    (k : Nat) → (j : ObsSign k) → (a : CD R 3) → (X : CD R (k + 3)) →
    cdMul (cdConj (cdEmbedBlock j a)) (cdMul (cdEmbedBlock j a) X) = cdScale (cdNormSq a) X ∧
    cdMul (cdEmbedBlock j a) (cdMul (cdConj (cdEmbedBlock j a)) X) = cdScale (cdNormSq a) X ∧
    cdMul (cdMul X (cdEmbedBlock j a)) (cdConj (cdEmbedBlock j a)) = cdScale (cdNormSq a) X ∧
    cdMul (cdMul X (cdConj (cdEmbedBlock j a))) (cdEmbedBlock j a) = cdScale (cdNormSq a) X
  | 0, .base, a, X =>
      ⟨cd3_conj_mul_left a X, cd3_mul_conj_left a X,
       cd3_mul_conj_right a X, cd3_conj_mul_right a X⟩
  | k + 1, .flip false jr, a, (x, y) => by
      have ihx := embedBlock_alternativity_cancel k jr a x
      have ihy := embedBlock_alternativity_cancel k jr a y
      exact step_embed_cancel_left (cdEmbedBlock jr a) x y (cdNormSq a)
        ihx.1 ihx.2.1 ihx.2.2.1 ihx.2.2.2 ihy.2.2.1 ihy.2.2.2
  | k + 1, .flip true jr, a, (x, y) => by
      have ihx := embedBlock_alternativity_cancel k jr a x
      have ihy := embedBlock_alternativity_cancel k jr a y
      exact step_embed_cancel_right (cdEmbedBlock jr a) x y (cdNormSq a)
        ihx.1 ihx.2.2.2 ihy.2.1

/-- **Any-Block Universal Folding Decoder Identity (ALL `k : Nat`, ANY `8D` Block `j`):**
    Multiplying the `j`-th Hadamard-folded reading sum by `\overline{E_j(a_j)}` recovers
    `2^k ‖a_j‖² • X` directly from ANY single octonionic block `a_j` of `A` — bypassing
    all higher-dimensional zero divisors via the `8D` octonionic core. -/
theorem any_block_folding_decoder {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A X : CD R (k + 3)) :
    cdMul (cdConj (cdEmbedBlock j (cdGetBlock j A)))
      (cdListSum ((allObsSigns k).map fun s =>
        cdScale (hadamardWeight s j) (cdMul (mkObserver s A) X))) =
      cdScale (pow2R k * cdNormSq (cdGetBlock j A)) X := by
  rw [any_block_hadamard_collapse, cdMul_scale_right,
      (embedBlock_alternativity_cancel k j (cdGetBlock j A) X).1, ← cdScale_mul]

/-- Explicit Any-Block linear decoder reconstructing `X` from the `2^k` raw readings via block `j`. -/
def decodeAnyBlock {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A : CD R (k + 3)) (invBlockScale : R)
    (readings : ObsSign k → CD R (k + 3)) : CD R (k + 3) :=
  cdScale invBlockScale
    (cdMul (cdConj (cdEmbedBlock j (cdGetBlock j A)))
      (cdListSum ((allObsSigns k).map fun s => cdScale (hadamardWeight s j) (readings s))))

/-- **Exact Left-Inverse Recovery via Any Invertible `8D` Block (`decodeAnyBlock`):**
    Whenever `invBlockScale * (2^k ‖a_j‖²) = 1`, `decodeAnyBlock` reconstructs every state `X`
    identically from the `2^k` raw readings. -/
theorem decode_any_block_exact {R : Type} [CommRing R] (k : Nat) (j : ObsSign k)
    (A X : CD R (k + 3)) (invBlockScale : R)
    (hinv : invBlockScale * (pow2R k * cdNormSq (cdGetBlock j A)) = 1) :
    decodeAnyBlock k j A invBlockScale (fun s => cdMul (mkObserver s A) X) = X := by
  unfold decodeAnyBlock
  rw [any_block_folding_decoder, ← cdScale_mul, hinv, cdScale_one]

/-- **32D `mod 5` Epistemological Separation Witness (Decoder Failure ≠ Information Loss):**
    For the 32D zero divisor `probe = (sedWitnessA, 2 • sedWitnessA) : CD Int 5`:
    1. The global conjugate-back decoder produces `40 • Z`, which vanishes identically `mod 5` (`40 % 5 = 0`).
    2. The Any-Block Folding Decoder recovers `4 • Z` on block `0` and `16 • Z` on block `2`,
       both invertible `mod 5` (`4 % 5 = 4`, `16 % 5 = 1`), proving that the `4` raw readings
       preserve `100%` of `Z mod 5` even where the naive global decoder collapses to zero. -/
theorem pathion_mod5_decoder_separation (Z : CD Int 5) :
    let probe : CD Int 5 := (sedWitnessA, cdScale 2 sedWitnessA)
    let j0 : ObsSign 2 := .flip false (.flip false .base)
    let j2 : ObsSign 2 := .flip true  (.flip false .base)
    (40 : Int) % 5 = 0 ∧
    (4 : Int) % 5 = 4 ∧
    (16 : Int) % 5 = 1 ∧
    cdListSum ((allObsSigns 2).map fun s =>
      cdMul (cdConj (mkObserver s probe)) (cdMul (mkObserver s probe) Z)) = cdScale 40 Z ∧
    cdMul (cdConj (cdEmbedBlock j0 (cdGetBlock j0 probe)))
      (cdListSum ((allObsSigns 2).map fun s =>
        cdScale (hadamardWeight s j0) (cdMul (mkObserver s probe) Z))) = cdScale 4 Z ∧
    cdMul (cdConj (cdEmbedBlock j2 (cdGetBlock j2 probe)))
      (cdListSum ((allObsSigns 2).map fun s =>
        cdScale (hadamardWeight s j2) (cdMul (mkObserver s probe) Z))) = cdScale 16 Z := by
  dsimp only
  have hglob := (pathion_nonorthogonal_recovery_witness Z).2.2.2.2
  have hn0 : cdNormSq (cdGetBlock (.flip false (.flip false .base))
      ((sedWitnessA, cdScale 2 sedWitnessA) : CD Int 5)) = (1 : Int) := by decide
  have hn2 : cdNormSq (cdGetBlock (.flip true (.flip false .base))
      ((sedWitnessA, cdScale 2 sedWitnessA) : CD Int 5)) = (4 : Int) := by decide
  have hb0 := any_block_folding_decoder 2 (.flip false (.flip false .base))
      ((sedWitnessA, cdScale 2 sedWitnessA) : CD Int 5) Z
  have hb2 := any_block_folding_decoder 2 (.flip true (.flip false .base))
      ((sedWitnessA, cdScale 2 sedWitnessA) : CD Int 5) Z
  rw [hn0] at hb0
  rw [hn2] at hb2
  refine ⟨by decide, by decide, by decide, hglob, ?_, ?_⟩
  · simpa [pow2R] using hb0
  · simpa [pow2R] using hb2

end IdentityGenerator.HopfAndSedenions
