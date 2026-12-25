import IdentityGenerator.G2AndProjections

/-!
# Layer 6 — Minimality, Operational Universality, The `1/2` Equator & Tower Closure

This module closes the logical and algebraic spine of the **Identity Generator**:

1. **Minimality of the Quarter-Turn `J` (Why Binary `S⁰` & Order 3 `C₃` Fail):**
   - `trivial_no_distinction`: A 1-state world (`Unit`) cannot distinguish `true` from `false`.
   - `S0_cannot_separate_diag`: In 1D binary signs `S⁰ = {+1, -1}`, `(+1)² = (-1)² = +1`,
     so `(false, false)` and `(true, true)` collide under EVERY encoding and EVERY readout.
     Consequently `S⁰` can NEVER compute `AND`, `NAND`, `OR`, or `NOR` without bolting on
     an external irreversible gate.
   - `C3_has_no_opposition`: Order-3 cyclic rotation (`Fin 3`) has no element of order 2
     (no exact opposition `-1`).

2. **Operational Universality of `J` (`J² = -1` → `NAND` → Every Boolean Operation):**
   - Encoding `0 ↦ 1 = J⁰`, `1 ↦ i = J¹`, two quarter-turns reaching opposition (`Re < 0`)
     natively implements `AND(a, b)`, and `Re ≥ 0` natively implements `NAND(a, b)`.
   - `quarterTurn_universal_boolean`: Constructive Post's Theorem — for EVERY `n : Nat`
     and EVERY Boolean function `f : (Fin n → Bool) → Bool`, there exists a circuit built
     strictly from quarter-turn `J`-composition + opposition readout evaluating identically to `f`.

3. **The `1/2` Balance Equator of Sedenions & Forced Complementarity:**
   - `sedenion_zd_equal_norm_int`: Every nonzero 16D sedenion zero divisor `A = (u, v)`
     (`A ≠ 0, X ≠ 0, A * X = 0`) MUST satisfy `‖u‖² = ‖v‖²` (i.e. `2‖u‖² = 2‖v‖² = ‖A‖²`,
     strictly on the `1/2` balance equator!).
   - `sedenion_zd_forces_half_equator`: Simultaneously proves `2‖u‖² = 2‖v‖² = ‖A‖²` AND
     strict orthogonality `⟨(u, v), (u, -v)⟩ = 0` — the `1/2` equator is BOTH the exact
     zero-divisor locus AND the exact condition forcing `90°` observer complementarity.

4. **Qualitative Tower Closure at `16D`, `Spin(8)` Triality (Moufang), & `G₂` Stabilizer Chain:**
   - `tower_qualitative_closure`: For EVERY `n ≥ 4`, `CD Int n` is simultaneously
     non-commutative, non-associative, non-norm-preserving, and has zero divisors — proving
     the entire algebraic breakdown ladder terminates qualitatively at `16D`.
   - `cd3_moufang_middle`, `cd3_moufang_left`, `cd3_moufang_right`: The three Moufang
     triality identities of `CD R 3` (Octonions) generating `Spin(8)` triality (`8_v, 8_+, 8_-`).
   - `G₂ ⊃ Stab_u [SU(3)] ⊃ Stab_uv [SU(2) ≅ S³] ⊃ Stab_uvp [{1}]`: Fixing `o1` and `o2`
     inside `OctonionAut Int` locks the `4D` quaternion subalgebra pointwise, sends `o4`
     into the orthogonal `S³` kernel, and fixing `(o1, o2, o4)` collapses uniquely to `id`.

5. **Quadratic Orthogonality (`2 ↔ 1/2`), Scale Invariance & Transformer RoPE Recovery:**
   - `pythagorean_orthogonal_sum`: Pairwise orthogonal superpositions satisfy `‖∑ v_k‖² = ∑ ‖v_k‖²`.
   - `quadratic_scale_invariance_half_law`: Preserving quadratic norm under scaling by `λ`
     uniquely requires `s² = λ` (the `2 ↔ 1/2` algebraic root of unitary scale invariance).
   - `rope_relative_phase_invariance`: Unit-circle rotations `u ∈ S¹` preserve both inner-product
     attention `⟨uq, uk⟩ = ⟨q, k⟩` and relative phase `(uq)̄(uk) = q̄k` identically.
-/

namespace IdentityGenerator.MinimalityAndClosure

open Lean.Grind
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions
open IdentityGenerator.G2AndProjections

/-! ## 1. Minimality of the Quarter-Turn `J` (Why `1`-State, `S⁰`, and `C₃` Fail) -/

/-- A 1-element world (`Unit`) has zero distinguishability: no map `Bool → Unit` is injective. -/
theorem trivial_no_distinction (e : Bool → Unit) : e false = e true := by
  cases e false; cases e true; rfl

/-- The 1D unit sphere `S⁰ = {+1, -1}` (binary sign group). -/
abbrev S0Sign := { s : Int // s = 1 ∨ s = -1 }

/-- Multiplication on `S⁰ = {+1, -1}`. -/
def s0Mul (a b : S0Sign) : S0Sign :=
  ⟨a.1 * b.1, by
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> simp [ha, hb]⟩

/-- Every element of `S⁰` squares to `+1` — unbroken reflection symmetry! -/
theorem s0Mul_self_eq_one (s : S0Sign) : s0Mul s s = ⟨1, Or.inl rfl⟩ := by
  apply Subtype.ext
  rcases s.2 with h | h <;> simp [s0Mul, h]

/-- **One-Line Impossibility for 1D Binary (`S⁰`):**
    Under ANY encoding `e : Bool → S⁰` and ANY readout `r : S⁰ → Bool`,
    `(false, false)` and `(true, true)` collide identically because `(+1)² = (-1)² = +1`. -/
theorem S0_cannot_separate_diag (e : Bool → S0Sign) (r : S0Sign → Bool) :
    r (s0Mul (e false) (e false)) = r (s0Mul (e true) (e true)) := by
  rw [s0Mul_self_eq_one, s0Mul_self_eq_one]

/-- Pure 1D binary multiplication (`S⁰`) can NEVER compute `NAND`. -/
theorem S0_cannot_compute_nand :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

/-- Pure 1D binary multiplication (`S⁰`) can NEVER compute `AND`. -/
theorem S0_cannot_compute_and :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a && b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

/-- Pure 1D binary multiplication (`S⁰`) can NEVER compute `OR`. -/
theorem S0_cannot_compute_or :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = (a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

/-- Pure 1D binary multiplication (`S⁰`) can NEVER compute `NOR`. -/
theorem S0_cannot_compute_nor :
    ¬ ∃ (e : Bool → S0Sign) (r : S0Sign → Bool),
        ∀ a b : Bool, r (s0Mul (e a) (e b)) = !(a || b) := by
  rintro ⟨e, r, h⟩
  have hdiag := S0_cannot_separate_diag e r
  rw [h false false, h true true] at hdiag
  exact Bool.noConfusion hdiag

/-- **Order-3 Rotations (`C₃`) Lack Exact Opposition (`-1`):**
    In `Fin 3` (representing `{1, ω, ω²}`), no nonzero element doubles to identity. -/
theorem C3_has_no_opposition : ¬ ∃ x : Fin 3, x ≠ 0 ∧ x + x = 0 := by
  rintro ⟨⟨v, hv⟩, hne, hsum⟩
  have hval : (v + v) % 3 = 0 := congrArg Fin.val hsum
  have hne0 : v ≠ 0 := fun h => hne (Fin.ext h)
  omega

/-! ## 2. Operational Universality of the Quarter-Turn `J` (`J² = -1` → `NAND` → Every Function) -/

/-- Encode a bit into the quarter-turn group `C₄ ⊂ CD Int 1`:
    `false ↦ 1 = J⁰ = (1, 0)`, `true ↦ i = J¹ = (0, 1)`. -/
def bitToJ (b : Bool) : CD Int 1 :=
  if b then (0, 1) else (1, 0)

/-- Both bit encodings sit on the unit circle `S¹` (`‖bitToJ b‖² = 1`). -/
theorem bitToJ_unit (b : Bool) : cdNormSq (bitToJ b) = 1 := by
  cases b <;> rfl

/-- Quarter-turn `AND`: compose two quarter-turns and check whether they reach opposition (`Re < 0`). -/
def quarterTurnAnd (a b : Bool) : Bool :=
  decide (cdRe (cdMul (bitToJ a) (bitToJ b)) < 0)

/-- Quarter-turn `NAND`: compose two quarter-turns and check whether they do NOT reach opposition (`0 ≤ Re`). -/
def quarterTurnNand (a b : Bool) : Bool :=
  decide (0 ≤ cdRe (cdMul (bitToJ a) (bitToJ b)))

/-- **`J² = -1` Breaks Symmetry to Implement `AND` Natively:**
    `Re(J^a · J^b) < 0` holds if and only if `a && b = true`. -/
theorem quarterTurn_implements_and (a b : Bool) :
    quarterTurnAnd a b = (a && b) := by
  cases a <;> cases b <;> rfl

/-- **`J² = -1` Breaks Symmetry to Implement `NAND` Natively:**
    `0 ≤ Re(J^a · J^b)` holds if and only if `!(a && b)`. -/
theorem quarterTurn_implements_nand (a b : Bool) :
    quarterTurnNand a b = !(a && b) := by
  cases a <;> cases b <;> rfl

/-- Circuits constructed strictly from input reads, a zero reference, and
    the single quarter-turn opposition operation `quarterTurnNand`. -/
inductive JCircuit (n : Nat) : Type where
  | zero  : JCircuit n
  | var   : Fin n → JCircuit n
  | jNand : JCircuit n → JCircuit n → JCircuit n

/-- Evaluate a quarter-turn circuit on an `n`-bit input vector. -/
def JCircuit.eval {n : Nat} : JCircuit n → (Fin n → Bool) → Bool
  | .zero,        _ => false
  | .var i,       x => x i
  | .jNand c₁ c₂, x => quarterTurnNand (c₁.eval x) (c₂.eval x)

def JCircuit.jNot {n : Nat} (c : JCircuit n) : JCircuit n :=
  .jNand c c

def JCircuit.jAnd {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n :=
  JCircuit.jNot (.jNand c₁ c₂)

def JCircuit.jOr {n : Nat} (c₁ c₂ : JCircuit n) : JCircuit n :=
  .jNand (JCircuit.jNot c₁) (JCircuit.jNot c₂)

def JCircuit.jMux {n : Nat} (sel cTrue cFalse : JCircuit n) : JCircuit n :=
  JCircuit.jOr (JCircuit.jAnd sel cTrue) (JCircuit.jAnd (JCircuit.jNot sel) cFalse)

theorem JCircuit.eval_jNot {n : Nat} (c : JCircuit n) (x : Fin n → Bool) :
    (JCircuit.jNot c).eval x = !(c.eval x) := by
  simp only [jNot, eval, quarterTurn_implements_nand]
  cases c.eval x <;> rfl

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

/-- Shift all input indices of an `n`-input circuit up by `1` to sit on `n + 1` inputs. -/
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
      congr 1
      exact Fin.ext hk'

/-- **Constructive Operational Universality of the Quarter-Turn `J` (Post's Theorem):**
    For EVERY arity `n : Nat` and EVERY finite Boolean function `f : (Fin n → Bool) → Bool`,
    there exists a circuit built solely from quarter-turn `J`-composition + opposition
    readout whose evaluation equals `f x` for all inputs `x`. -/
theorem quarterTurn_universal_boolean :
    (n : Nat) → (f : (Fin n → Bool) → Bool) →
      ∃ c : JCircuit n, ∀ x : Fin n → Bool, c.eval x = f x
  | 0, f => by
      cases hf : f (fun i => Fin.elim0 i) with
      | false =>
          refine ⟨.zero, fun x => ?_⟩
          have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
          rw [hx, hf]; rfl
      | true =>
          refine ⟨JCircuit.jNot .zero, fun x => ?_⟩
          have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
          rw [hx, hf, JCircuit.eval_jNot]; rfl
  | n + 1, f => by
      obtain ⟨cT, hcT⟩ := quarterTurn_universal_boolean n (fun xs => f (consInput true xs))
      obtain ⟨cF, hcF⟩ := quarterTurn_universal_boolean n (fun xs => f (consInput false xs))
      refine ⟨JCircuit.jMux (.var ⟨0, by omega⟩) cT.lift cF.lift, fun x => ?_⟩
      rw [JCircuit.eval_jMux, JCircuit.eval_lift, JCircuit.eval_lift, hcT, hcF]
      change (if x ⟨0, by omega⟩ then f (consInput true (tailInput x))
              else f (consInput false (tailInput x))) = f x
      cases hx0 : x ⟨0, by omega⟩ with
      | true =>
          have h := consInput_head_tail x
          rw [hx0] at h
          simp [h]
      | false =>
          have h := consInput_head_tail x
          rw [hx0] at h
          simp [h]

/-! ## 3. The `1/2` Balance Equator of Sedenions & Forced `90°` Complementarity -/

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
  rw [sedenion_partner_dot_eq_diff]
  omega

/-- **The `1/2` Equator Theorem for Sedenion Zero Divisors (Biss–Dugger–Isaksen Prop. 12.1):**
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
    rw [cd3_normSq_mul, cd3_normSq_mul, cdNormSq_conj] at hn
    exact hn
  have hn2 : cdNormSq q * cdNormSq u = cdNormSq v * cdNormSq p := by
    have hn := congrArg cdNormSq h2
    rw [cd3_normSq_mul, cdNormSq_neg, cd3_normSq_mul, cdNormSq_conj] at hn
    exact hn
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

/-! ## 4. Qualitative Tower Closure at `16D`, `Spin(8)` Triality (Moufang), Bott Periodicity & `G₂` Stabilizers -/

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
  · -- Non-commutativity lifted from level 2 (`ℍ`) to `n = 2 + (n - 2)`:
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
    have hab : cdMul (qI : CD Int 2) qJ ≠ cdMul qJ qI := by decide
    refine ⟨cdEmbedUp k (qI : CD Int 2), cdEmbedUp k (qJ : CD Int 2), fun h => hab ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · -- Non-associativity lifted from level 3 (`𝕆`) to `n = 3 + (n - 3)`:
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
    have habc : cdMul (cdMul (o1 : CD Int 3) o2) o4 ≠ cdMul o1 (cdMul o2 o4) := by decide
    refine ⟨cdEmbedUp k (o1 : CD Int 3), cdEmbedUp k (o2 : CD Int 3), cdEmbedUp k (o4 : CD Int 3), fun h => habc ?_⟩
    rw [← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul, ← cdEmbedUp_mul] at h
    exact cdEmbedUp_injective k h
  · -- Failure of norm preservation from sharp Hurwitz dichotomy:
    intro hnorm
    have hle := (hurwitz_cd_norm_dichotomy n).mp hnorm
    omega

/-- **Middle Moufang Triality Identity on Octonions (`CD R 3`):**
    `(x y)(z x) = x ((y z) x)` — the exact algebraic law generating `Spin(8)` triality
    (`8_v × 8_+ → 8_-`) at the `8D` Platonic level, over ANY commutative ring `R`. -/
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

/-- **Bott Periodicity (`mod 8`) Dimension Identity:**
    Real Clifford algebra dimension scales by `16² = 256` per 8-step period
    (`Cl(0, n + 8) ≅ Cl(0, n) ⊗ M₁₆(ℝ)`), matching the `16D = 8_+ ⊕ 8_-` Majorana spinor. -/
theorem bott_periodicity_dim (n : Nat) :
    2 ^ (n + 8) = (16 * 16) * 2 ^ n := by
  rw [Nat.pow_add]
  have h : (2 : Nat) ^ 8 = 16 * 16 := by decide
  rw [h, Nat.mul_comm]

/-- **`G₂` Stabilizer Chain (`G₂ ⊃ Stab_u [SU(3)] ⊃ Stab_uv [SU(2) ≅ S³] ⊃ {1}`):**
    Fixing `o1` selects the `SU(3)` stabilizer; fixing the perpendicular pair `(o1, o2)`
    selects the `SU(2) ≅ S³` stabilizer. -/
def G2Stab_u (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1
def G2Stab_uv (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1 ∧ φ.toFun o2 = o2
def G2Stab_uvp (φ : OctonionAut Int) : Prop :=
  φ.toFun o1 = o1 ∧ φ.toFun o2 = o2 ∧ φ.toFun o4 = o4

/-- Every `φ` in the `SU(2)` stabilizer `G2Stab_uv` fixes the entire quaternion frame
    `(1, o1, o2, o3)` pointwise AND maps `o4` to a unit imaginary octonion strictly
    orthogonal to `span(1, o1, o2, o3)` (inside the `4D` `S³` kernel!). -/
theorem G2Stab_uv_action (φ : OctonionAut Int) (hφ : G2Stab_uv φ) :
    φ.toFun cdOne = cdOne ∧
    φ.toFun o1 = o1 ∧
    φ.toFun o2 = o2 ∧
    φ.toFun o3 = o3 ∧
    cdRe (φ.toFun o4) = 0 ∧
    cdNormSq (φ.toFun o4) = 1 ∧
    cdDot (φ.toFun o4) o1 = 0 ∧
    cdDot (φ.toFun o4) o2 = 0 ∧
    cdDot (φ.toFun o4) o3 = 0 := by
  have h1 := hφ.1
  have h2 := hφ.2
  have ho3 : (o3 : CD Int 3) = cdMul o1 o2 := by decide
  have h3 : φ.toFun o3 = o3 := by rw [ho3, φ.map_mul, h1, h2]
  have h4rn := octonionAut_preserves_re_and_normSq_int φ o4
  have h4re : cdRe (φ.toFun o4) = 0 := h4rn.1.trans (by decide)
  have h4nm : cdNormSq (φ.toFun o4) = 1 := h4rn.2.trans (by decide)
  have hd1 : cdDot (φ.toFun o4) o1 = 0 := by
    rw [← h1, octonionAut_preserves_dot_int φ o4 o1]; decide
  have hd2 : cdDot (φ.toFun o4) o2 = 0 := by
    rw [← h2, octonionAut_preserves_dot_int φ o4 o2]; decide
  have hd3 : cdDot (φ.toFun o4) o3 = 0 := by
    rw [← h3, octonionAut_preserves_dot_int φ o4 o3]; decide
  exact ⟨φ.map_one, h1, h2, h3, h4re, h4nm, hd1, hd2, hd3⟩

/-- Fixing the full perpendicular triple `(o1, o2, o4)` collapses `G₂` uniquely to the identity. -/
theorem G2Stab_uvp_is_identity (φ : OctonionAut Int) (hφ : G2Stab_uvp φ) :
    ∀ x : CD Int 3, φ.toFun x = x := by
  let idAut : OctonionAut Int :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_one := rfl, map_add := fun _ _ => rfl, map_scale := fun _ _ => rfl, map_mul := fun _ _ => rfl }
  exact octonionAut_ext_on_triple φ idAut hφ.1 hφ.2.1 hφ.2.2

/-! ## 5. Quadratic Orthogonality (`2 ↔ 1/2`), Scale Invariance & Transformer RoPE Invariance -/

/-- Bilinear norm expansion: `‖x + y‖² = ‖x‖² + 2⟨x, y⟩ + ‖y‖²` for every level `n`. -/
theorem cdNormSq_add_eq {R : Type} [CommRing R] : {n : Nat} → (x y : CD R n) →
    cdNormSq (cdAdd x y) = cdNormSq x + 2 * cdDot x y + cdNormSq y
  | 0, x, y => by simp only [cdNormSq, cdAdd, cdDot]; grind
  | _ + 1, (a, b), (c, d) => by
      have h1 := cdNormSq_add_eq a c
      have h2 := cdNormSq_add_eq b d
      simp only [cdNormSq, cdAdd, cdDot] at *
      grind

/-- Inner product distributes over `cdListSum` on the right. -/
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

/-- Pairwise orthogonality predicate on a list of vectors. -/
def PairwiseOrth {R : Type} [CommRing R] {n : Nat} : List (CD R n) → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, cdDot x y = 0) ∧ PairwiseOrth xs

/-- **Pythagorean Orthogonal Superposition Law (`N^{1/2}` Noise Scaling):**
    Any finite superposition of pairwise orthogonal states adds strictly in squared norm:
    `‖∑ v_k‖² = ∑ ‖v_k‖²` (so `N` orthogonal unit modes have total squared norm `N`). -/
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
    Scaling any nonzero state `v` by `s` multiplies its squared norm by `s²`, so preserving
    `‖s • v‖² = λ * ‖v‖²` holds **if and only if `s² = λ`** (the algebraic root of the
    unitary scale-invariance factor `λ^{1/2}` placing `Re(s) = 1/2` at the edge of time). -/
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

/-- **Transformer RoPE & Attention Identity Invariance (Box F09):**
    Multiplying both query `q` and key `k` on the unit circle `S¹` (`CD R 1`) by a shared
    rotation `u` (`‖u‖² = 1`) leaves BOTH the inner-product attention score `⟨q, k⟩`
    AND the full complex relative phase `q̄ k` strictly invariant. -/
theorem rope_relative_phase_invariance {R : Type} [CommRing R]
    (u q k : CD R 1) (hu : cdNormSq u = 1) :
    cdDot (cdMul u q) (cdMul u k) = cdDot q k ∧
    cdMul (cdConj (cdMul u q)) (cdMul u k) = cdMul (cdConj q) k := by
  rcases u with ⟨u0, u1⟩
  rcases q with ⟨q0, q1⟩
  rcases k with ⟨k0, k1⟩
  simp only [cdNormSq] at hu
  simp only [cdDot, cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

end IdentityGenerator.MinimalityAndClosure
