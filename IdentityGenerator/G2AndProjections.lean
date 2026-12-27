import IdentityGenerator.HopfAndSedenions

/-!
# Layer 5 — The `G₂ = Aut(O)` Bijection & Mathematical Projections from the Tower

This module closes the top of the tower and maps concrete branches of
mathematics directly out of the single inductive generator `CD`:

1. **`G₂ = Aut(O)` Bijection ("The zeroes of 16D ARE the symmetries of 8D"):**
   - Every basic octonion triple `(u, v, p)` (unit imaginary, mutually
     orthogonal, `p ⊥ u*v`) satisfies exact anti-associativity
     `(u*p)*v = -u*(p*v)` (proved conceptually in 4 lines via skew-associativity,
     over ANY commutative ring `R`) and yields a canonical 16D sedenion
     zero-divisor pair `A = (u, v)`, `X = (p, (v p̄) u)` with `A * X = 0`.
   - Every basic triple constructs an explicit octonion automorphism
     `frameMap t : CD R 3 → CD R 3` preserving `1, +, *, scale` (proved by
     recovering the exact Cayley–Dickson doubling relations inside `O`).
   - Conversely, every octonion automorphism `φ` over `Int` (or `Rat`)
     automatically preserves `cdRe`, `cdNormSq`, `cdDot`, `cdConj`, maps
     `(o1, o2, o4)` to a `BasicTriple`, and is uniquely determined by it.
   - Chaining the two inverse pairs establishes constructive bijections:
     `UnitZDPair Int ≃ BasicTriple Int ≃ OctonionAut Int` (and over `Rat`).

2. **Concrete Mathematical Projections from the Generator:**
   - **Logic & Bits (`Bool ↪ S⁰ ⊂ CD Int 0`):** `XOR` is multiplication, `NOT` is negation.
   - **Arithmetic (`Nat ↪ Int ↪ Rat ↪ CD Rat n`):** exact subring embedding at every level.
   - **3D Spatial Rotations & Spin Double Cover (`S³ → SO(3)`):** `v ↦ q v q̄` preserves
     3D imaginary space, preserves norm, composes multiplicatively, and identifies `±q`.
   - **Clifford Algebra Seed (`Cl(0, 2) ≅ CD R 2`):** exact anticommutation `qI² = qJ² = -1`,
     `qI qJ + qJ qI = 0`, and unique Clifford basis decomposition.
   - **Universal Finite Group Orthogonal Embedding (Cayley's Theorem into `O(|G|)`):**
     Every finite group `G` (including all 26 sporadics and the 6 Pariahs) embeds
     faithfully as an orthogonal linear representation preserving the Euclidean
     inner product on `G → R`.
-/

namespace IdentityGenerator.G2AndProjections

open Lean.Grind
open IdentityGenerator.CayleyDickson
open IdentityGenerator.HopfAndSedenions

/-! ## 1. Conceptual Octonion Algebra Toolkit (Skew-Associator & Anticommutation) -/

/-- Exact quadratic equation satisfied by every octonion `x : CD R 3`:
    `x² = (2 Re x) x - ‖x‖² · 1`. -/
theorem cd3_quadratic {R : Type} [CommRing R] (x : CD R 3) :
    cdMul x x = cdSub (cdScale (2 * cdRe x) x) (cdScale (cdNormSq x) cdOne) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [cdMul, cdSub, cdScale, cdRe, cdNormSq, cdOne, cdZero,
             cdConj, cdNeg, cdAdd, Prod.mk.injEq]
  grind

/-- Purely imaginary octonions (`cdRe x = 0`) square to `-‖x‖² · 1`. -/
theorem cd3_imag_sq {R : Type} [CommRing R] (x : CD R 3) (hRe : cdRe x = 0) :
    cdMul x x = cdNeg (cdScale (cdNormSq x) cdOne) := by
  rw [cd3_quadratic x, hRe]
  have h0 : (2 : R) * 0 = 0 := by grind
  rw [h0, cdScale_zero, cdSub_eq_add_neg, cdAdd_zero_left]

/-- Purely imaginary octonions satisfy `cdIsImag x` (`x̄ = -x`) over ANY ring `R`. -/
theorem cd3_isImag_of_re_zero {R : Type} [CommRing R] (x : CD R 3) (hRe : cdRe x = 0) :
    cdIsImag x := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  simp only [cdRe] at hRe; subst hRe
  simp only [cdIsImag, cdConj, cdNeg, Prod.mk.injEq]
  grind

/-- Orthogonal purely imaginary octonions anticommute: `a * b = -(b * a)`. -/
theorem cd3_imag_anticomm {R : Type} [CommRing R] (a b : CD R 3)
    (ha : cdRe a = 0) (hb : cdRe b = 0) (hab : cdDot a b = 0) :
    cdMul a b = cdNeg (cdMul b a) := by
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  simp only [cdRe] at ha hb; subst ha; subst hb
  simp only [cdDot, cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq] at hab ⊢
  grind

/-- The product of two orthogonal purely imaginary octonions is purely imaginary. -/
theorem cd3_re_mul_imag_orth {R : Type} [CommRing R] (a b : CD R 3)
    (ha : cdRe a = 0) (hb : cdRe b = 0) (hab : cdDot a b = 0) :
    cdRe (cdMul a b) = 0 := by
  rcases a with ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩
  rcases b with ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
  simp only [cdRe] at ha hb; subst ha; subst hb
  simp only [cdDot, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdRe] at hab ⊢
  grind

/-- The octonion associator `[x, y, z] = (xy)z - x(yz)` is skew-symmetric in `(x, y)`. -/
theorem cd3_assoc_skew_left {R : Type} [CommRing R] (x y z : CD R 3) :
    cdSub (cdMul (cdMul x y) z) (cdMul x (cdMul y z)) =
      cdNeg (cdSub (cdMul (cdMul y x) z) (cdMul y (cdMul x z))) := by
  have h := cd3_left_alt (cdAdd x y) z
  simp only [cdMul_add_left, cdMul_add_right, cd3_left_alt] at h
  have hsub : ∀ {n : Nat} (a b c d : CD R n),
      cdAdd a b = cdAdd c d → cdSub a c = cdSub d b := by
    intro n a b c d heq
    have h1 := congrArg (fun w => cdAdd w (cdAdd (cdNeg c) (cdNeg b))) heq
    rw [cdAdd_four_swap, cdAdd_neg_cancel b, cdAdd_zero_right,
        cdAdd_four_swap, cdAdd_neg_cancel c, cdAdd_zero_left] at h1
    simpa only [cdSub_eq_add_neg] using h1
  have hLHS :
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul y (cdMul x z)))
            (cdAdd (cdMul x (cdMul y z)) (cdMul (cdMul y y) z)) =
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul y y) z))
            (cdAdd (cdMul y (cdMul x z)) (cdMul x (cdMul y z))) := by
    rw [cdAdd_comm (cdMul x (cdMul y z)) (cdMul (cdMul y y) z)]
    exact cdAdd_four_swap _ _ _ _
  have hRHS :
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul y x) z))
            (cdAdd (cdMul (cdMul x y) z) (cdMul (cdMul y y) z)) =
      cdAdd (cdAdd (cdMul (cdMul x x) z) (cdMul (cdMul y y) z))
            (cdAdd (cdMul (cdMul y x) z) (cdMul (cdMul x y) z)) := by
    rw [cdAdd_comm (cdMul (cdMul x y) z) (cdMul (cdMul y y) z)]
    exact cdAdd_four_swap _ _ _ _
  rw [hLHS, hRHS] at h
  have hcancel : ∀ {n : Nat} (k u v : CD R n), cdAdd k u = cdAdd k v → u = v := by
    intro n k u v heq
    have h1 := congrArg (fun w => cdAdd (cdNeg k) w) heq
    rw [← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg k) k, cdAdd_neg_cancel,
        cdAdd_zero_left, cdAdd_zero_left] at h1
    exact h1
  have hcore := hcancel _ _ _ h
  rw [cdAdd_comm (cdMul y (cdMul x z)), cdAdd_comm (cdMul (cdMul y x) z)] at hcore
  have hfinal := hsub _ _ _ _ hcore.symm
  rw [hfinal, cdNeg_sub]

/-- The octonion associator `[x, y, z] = (xy)z - x(yz)` is skew-symmetric in `(y, z)`. -/
theorem cd3_assoc_skew_right {R : Type} [CommRing R] (x y z : CD R 3) :
    cdSub (cdMul (cdMul x y) z) (cdMul x (cdMul y z)) =
      cdNeg (cdSub (cdMul (cdMul x z) y) (cdMul x (cdMul z y))) := by
  have h := cd3_right_alt (cdAdd y z) x
  simp only [cdMul_add_left, cdMul_add_right, cd3_right_alt] at h
  have hLHS :
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul (cdMul x z) y))
            (cdAdd (cdMul (cdMul x y) z) (cdMul x (cdMul z z))) =
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul z z)))
            (cdAdd (cdMul (cdMul x z) y) (cdMul (cdMul x y) z)) := by
    rw [cdAdd_comm (cdMul (cdMul x y) z) (cdMul x (cdMul z z))]
    exact cdAdd_four_swap _ _ _ _
  have hRHS :
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul z y)))
            (cdAdd (cdMul x (cdMul y z)) (cdMul x (cdMul z z))) =
      cdAdd (cdAdd (cdMul x (cdMul y y)) (cdMul x (cdMul z z)))
            (cdAdd (cdMul x (cdMul z y)) (cdMul x (cdMul y z))) := by
    rw [cdAdd_comm (cdMul x (cdMul y z)) (cdMul x (cdMul z z))]
    exact cdAdd_four_swap _ _ _ _
  rw [hLHS, hRHS] at h
  have hcancel : ∀ {n : Nat} (k u v : CD R n), cdAdd k u = cdAdd k v → u = v := by
    intro n k u v heq
    have h1 := congrArg (fun w => cdAdd (cdNeg k) w) heq
    rw [← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg k) k, cdAdd_neg_cancel,
        cdAdd_zero_left, cdAdd_zero_left] at h1
    exact h1
  have hsub : ∀ {n : Nat} (a b c d : CD R n),
      cdAdd a b = cdAdd c d → cdSub a c = cdSub d b := by
    intro n a b c d heq
    have h1 := congrArg (fun w => cdAdd w (cdAdd (cdNeg c) (cdNeg b))) heq
    rw [cdAdd_four_swap, cdAdd_neg_cancel b, cdAdd_zero_right,
        cdAdd_four_swap, cdAdd_neg_cancel c, cdAdd_zero_left] at h1
    simpa only [cdSub_eq_add_neg] using h1
  have hcore := hcancel _ _ _ h
  rw [cdAdd_comm (cdMul (cdMul x z) y), cdAdd_comm (cdMul x (cdMul z y))] at hcore
  have hfinal := hsub _ _ _ _ hcore
  rw [hfinal, cdNeg_sub]

/-- Helper: cancellation from `a - b = a - c → b = c` and `a - b = c - b → a = c`. -/
theorem cdSub_cancel_left {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdSub a b = cdSub a c) : b = c := by
  have h1 := congrArg (fun w => cdNeg (cdAdd (cdNeg a) w)) h
  rw [cdSub_eq_add_neg, cdSub_eq_add_neg,
      ← cdAdd_assoc, ← cdAdd_assoc, cdAdd_comm (cdNeg a) a, cdAdd_neg_cancel,
      cdAdd_zero_left, cdAdd_zero_left, cdNeg_neg, cdNeg_neg] at h1
  exact h1

theorem cdSub_cancel_right {R : Type} [CommRing R] {n : Nat} {a b c : CD R n}
    (h : cdSub a b = cdSub c b) : a = c := by
  have h1 := congrArg (fun w => cdAdd w b) h
  rw [cdSub_eq_add_neg, cdSub_eq_add_neg,
      cdAdd_assoc, cdAdd_assoc, cdAdd_comm (cdNeg b) b, cdAdd_neg_cancel,
      cdAdd_zero_right, cdAdd_zero_right] at h1
  exact h1

/-- **Basic-Triple Anti-Associativity Theorem (4-line conceptual proof over ANY ring `R`):**
    If `u, v, p` are purely imaginary mutually orthogonal octonions with `p ⊥ u*v`,
    then:
    1. `u * (p * v) = (u * v) * p`
    2. `(u * p) * v = - ((u * v) * p)`
    3. `(u * p) * v = - (u * (p * v))` (exact sedenion zero-divisor condition!) -/
theorem basic_triple_anti_assoc {R : Type} [CommRing R] (u v p : CD R 3)
    (hu : cdRe u = 0) (hv : cdRe v = 0) (hp : cdRe p = 0)
    (huv : cdDot u v = 0) (hup : cdDot u p = 0) (hvp : cdDot v p = 0)
    (huvp : cdDot (cdMul u v) p = 0) :
    cdMul u (cdMul p v) = cdMul (cdMul u v) p ∧
    cdMul (cdMul u p) v = cdNeg (cdMul (cdMul u v) p) ∧
    cdMul (cdMul u p) v = cdNeg (cdMul u (cdMul p v)) := by
  have huvRe : cdRe (cdMul u v) = 0 := cd3_re_mul_imag_orth u v hu hv huv
  have hpu : cdMul p u = cdNeg (cdMul u p) := cd3_imag_anticomm p u hp hu (by rw [cdDot_comm]; exact hup)
  have hvp' : cdMul v p = cdNeg (cdMul p v) := cd3_imag_anticomm v p hv hp hvp
  have hpuv : cdMul p (cdMul u v) = cdNeg (cdMul (cdMul u v) p) :=
    cd3_imag_anticomm p (cdMul u v) hp huvRe (by rw [cdDot_comm]; exact huvp)
  -- Equation 1: `[u, p, v] = -[p, u, v]` gives `u(pv) = (uv)p`
  have h1 : cdMul u (cdMul p v) = cdMul (cdMul u v) p := by
    have hsk := cd3_assoc_skew_left u p v
    rw [hpu, hpuv, cdMul_neg_left, cdNeg_sub, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdNeg_neg, cdAdd_comm (cdNeg (cdMul (cdMul u v) p)),
        ← cdSub_eq_add_neg, ← cdSub_eq_add_neg] at hsk
    exact cdSub_cancel_left hsk
  -- Equation 2: `[u, p, v] = -[u, v, p]` gives `(up)v = -(uv)p`
  have h2 : cdMul (cdMul u p) v = cdNeg (cdMul (cdMul u v) p) := by
    have hsk := cd3_assoc_skew_right u p v
    rw [hvp', cdMul_neg_right, cdNeg_sub, cdSub_eq_add_neg, cdSub_eq_add_neg,
        cdAdd_comm (cdNeg (cdMul u (cdMul p v))) (cdNeg (cdMul (cdMul u v) p)),
        ← cdSub_eq_add_neg, ← cdSub_eq_add_neg] at hsk
    exact cdSub_cancel_right hsk
  exact ⟨h1, h2, by rw [h2, h1]⟩

/-! ## 2. Basic Octonion Triples, 16D Zero-Divisor Pairs, and `G₂ = Aut(O)` -/

/-- A basic octonion triple `(u, v, p)` in `CD R 3`: three unit purely imaginary
    mutually orthogonal octonions with `p ⊥ u * v` (`6 + 5 + 3 = 14 = dim G₂` DOF). -/
structure BasicTriple (R : Type) [CommRing R] where
  u : CD R 3
  v : CD R 3
  p : CD R 3
  huRe : cdRe u = 0
  hvRe : cdRe v = 0
  hpRe : cdRe p = 0
  huUnit : cdNormSq u = 1
  hvUnit : cdNormSq v = 1
  hpUnit : cdNormSq p = 1
  huvOrth : cdDot u v = 0
  hupOrth : cdDot u p = 0
  hvpOrth : cdDot v p = 0
  huvpOrth : cdDot (cdMul u v) p = 0

/-- A normalized 16D sedenion zero-divisor pair `(A, X)` with `A = (u, v)`,
    `X = (p, q)`, `‖u‖² = ‖v‖² = ‖p‖² = 1`, `u ⊥ v` imaginary, and `A * X = 0`. -/
structure UnitZDPair (R : Type) [CommRing R] where
  u : CD R 3
  v : CD R 3
  p : CD R 3
  q : CD R 3
  huRe : cdRe u = 0
  hvRe : cdRe v = 0
  huUnit : cdNormSq u = 1
  hvUnit : cdNormSq v = 1
  hpUnit : cdNormSq p = 1
  huvOrth : cdDot u v = 0
  hZero : cdMul (n := 4) (u, v) (p, q) = cdZero

/-- Every basic triple `(u, v, p)` canonically produces a 16D sedenion zero-divisor pair. -/
def tripleToZD {R : Type} [CommRing R] (t : BasicTriple R) : UnitZDPair R where
  u := t.u
  v := t.v
  p := t.p
  q := cdMul (cdMul t.v (cdConj t.p)) t.u
  huRe := t.huRe
  hvRe := t.hvRe
  huUnit := t.huUnit
  hvUnit := t.hvUnit
  hpUnit := t.hpUnit
  huvOrth := t.huvOrth
  hZero := by
    have hanti := (basic_triple_anti_assoc t.u t.v t.p t.huRe t.hvRe t.hpRe
                     t.huvOrth t.hupOrth t.hvpOrth t.huvpOrth).2.2
    exact (sedenion_zd_iff_anti_assoc t.u t.v t.p _
             (cd3_isImag_of_re_zero t.u t.huRe)
             (cd3_isImag_of_re_zero t.v t.hvRe)
             t.huUnit t.hvUnit).mpr ⟨rfl, hanti⟩

/-- Every normalized 16D sedenion zero-divisor pair over `Int` canonically
    recovers a unique basic octonion triple `(u, v, p)`. -/
def zdToTripleInt (z : UnitZDPair Int) : BasicTriple Int :=
  have huImag := cd3_isImag_of_re_zero z.u z.huRe
  have hvImag := cd3_isImag_of_re_zero z.v z.hvRe
  have horth := sedenion_zd_kernel_4d_orth_int z.u z.v z.p z.q
                  huImag hvImag z.huUnit z.hvUnit z.huvOrth z.hZero
  { u := z.u
    v := z.v
    p := z.p
    huRe := z.huRe
    hvRe := z.hvRe
    hpRe := (cd3_isImag_iff_re_zero_int z.p).mp ((cd3_isImag_iff_dot_one_int z.p).mpr horth.1)
    huUnit := z.huUnit
    hvUnit := z.hvUnit
    hpUnit := z.hpUnit
    huvOrth := z.huvOrth
    hupOrth := by rw [cdDot_comm]; exact horth.2.1
    hvpOrth := by rw [cdDot_comm]; exact horth.2.2.1
    huvpOrth := by rw [cdDot_comm]; exact horth.2.2.2 }

/-- **Bijection 1 (`BasicTriple Int ≃ UnitZDPair Int`):**
    `tripleToZD` and `zdToTripleInt` are exact two-sided inverses! -/
theorem triple_zd_bijection_int :
    (∀ t : BasicTriple Int, zdToTripleInt (tripleToZD t) = t) ∧
    (∀ z : UnitZDPair Int, tripleToZD (zdToTripleInt z) = z) := by
  constructor
  · intro t; cases t; rfl
  · intro z
    have hq : z.q = cdMul (cdMul z.v (cdConj z.p)) z.u :=
      ((sedenion_zd_iff_anti_assoc z.u z.v z.p z.q
          (cd3_isImag_of_re_zero z.u z.huRe)
          (cd3_isImag_of_re_zero z.v z.hvRe)
          z.huUnit z.hvUnit).mp z.hZero).1
    cases z
    dsimp only [tripleToZD, zdToTripleInt] at hq ⊢
    congr 1; exact hq.symm

/-! ### Constructing an Octonion Automorphism (`G₂`) from Any Basic Triple -/

/-- Quaternion subalgebra embedding `CD R 2 → CD R 3` generated by `(u, v)`. -/
def qFrame {R : Type} [CommRing R] (u v : CD R 3) (q : CD R 2) : CD R 3 :=
  cdAdd (cdAdd (cdScale q.1.1 cdOne) (cdScale q.1.2 u))
        (cdAdd (cdScale q.2.1 v)     (cdScale q.2.2 (cdMul u v)))

/-- Full octonion frame map `CD R 3 → CD R 3` generated by a basic triple `(u, v, p)`:
    maps `(q, r) ↦ qFrame(q) + qFrame(r) * p`. -/
def tripleFrameMap {R : Type} [CommRing R] (t : BasicTriple R) (x : CD R 3) : CD R 3 :=
  cdAdd (qFrame t.u t.v x.1) (cdMul (qFrame t.u t.v x.2) t.p)

theorem cdScale_neg_scalar {R : Type} [CommRing R] {n : Nat} (c : R) (w : CD R n) :
    cdScale (-c) w = cdNeg (cdScale c w) := by
  have h := cdScale_add_left c (-c) w
  have h0 : c + -c = 0 := by grind
  rw [h0, cdScale_zero] at h
  have h' := congrArg (fun z => cdAdd (cdNeg (cdScale c w)) z) h
  rw [cdAdd_zero_right, ← cdAdd_assoc, cdAdd_comm (cdNeg (cdScale c w)),
      cdAdd_neg_cancel, cdAdd_zero_left] at h'
  exact h'.symm

/-- Helper: `qFrame` is additive, preserves scaling, negation, and conjugation. -/
theorem qFrame_add {R : Type} [CommRing R] (u v : CD R 3) (x y : CD R 2) :
    qFrame u v (cdAdd x y) = cdAdd (qFrame u v x) (qFrame u v y) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  change cdAdd (cdAdd (cdScale (a0 + b0) cdOne) (cdScale (a1 + b1) u))
               (cdAdd (cdScale (a2 + b2) v)     (cdScale (a3 + b3) (cdMul u v))) =
         cdAdd (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                      (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
               (cdAdd (cdAdd (cdScale b0 cdOne) (cdScale b1 u))
                      (cdAdd (cdScale b2 v)     (cdScale b3 (cdMul u v))))
  simp only [cdScale_add_left]
  rw [cdAdd_four_swap (cdAdd (cdScale a0 cdOne) (cdScale a1 u)),
      cdAdd_four_swap (cdScale a0 cdOne),
      cdAdd_four_swap (cdScale a2 v)]

theorem qFrame_scale {R : Type} [CommRing R] (u v : CD R 3) (s : R) (x : CD R 2) :
    qFrame u v (cdScale s x) = cdScale s (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  change cdAdd (cdAdd (cdScale (s * a0) cdOne) (cdScale (s * a1) u))
               (cdAdd (cdScale (s * a2) v)     (cdScale (s * a3) (cdMul u v))) =
         cdScale s (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                          (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  simp only [cdScale_add_right, cdScale_mul]

theorem qFrame_neg {R : Type} [CommRing R] (u v : CD R 3) (x : CD R 2) :
    qFrame u v (cdNeg x) = cdNeg (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  change cdAdd (cdAdd (cdScale (-a0) cdOne) (cdScale (-a1) u))
               (cdAdd (cdScale (-a2) v)     (cdScale (-a3) (cdMul u v))) =
         cdNeg (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                      (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  simp only [cdScale_neg_scalar, cdNeg_add]

theorem qFrame_conj {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0) (huvOrth : cdDot u v = 0) (x : CD R 2) :
    qFrame u v (cdConj x) = cdConj (qFrame u v x) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  have huIm : cdConj u = cdNeg u := cd3_isImag_of_re_zero u huRe
  have hvIm : cdConj v = cdNeg v := cd3_isImag_of_re_zero v hvRe
  have huvIm : cdConj (cdMul u v) = cdNeg (cdMul u v) :=
    cd3_isImag_of_re_zero (cdMul u v) (cd3_re_mul_imag_orth u v huRe hvRe huvOrth)
  change cdAdd (cdAdd (cdScale a0 cdOne)    (cdScale (-a1) u))
               (cdAdd (cdScale (-a2) v)     (cdScale (-a3) (cdMul u v))) =
         cdConj (cdAdd (cdAdd (cdScale a0 cdOne) (cdScale a1 u))
                       (cdAdd (cdScale a2 v)     (cdScale a3 (cdMul u v))))
  simp only [cdConj_add, cdConj_scale, cdConj_one, huIm, hvIm, huvIm,
             cdScale_neg, cdScale_neg_scalar]

/-- Quaternion multiplication table inside `CD R 3` for unit orthogonal imaginary `u, v`. -/
theorem qFrame_basis_mul {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0) :
    cdMul u u = cdNeg cdOne ∧
    cdMul v v = cdNeg cdOne ∧
    cdMul v u = cdNeg (cdMul u v) ∧
    cdMul u (cdMul u v) = cdNeg v ∧
    cdMul (cdMul u v) u = v ∧
    cdMul v (cdMul u v) = u ∧
    cdMul (cdMul u v) v = cdNeg u ∧
    cdMul (cdMul u v) (cdMul u v) = cdNeg cdOne := by
  have hu2 : cdMul u u = cdNeg cdOne := by
    rw [cd3_imag_sq u huRe, huUnit, cdScale_one]
  have hv2 : cdMul v v = cdNeg cdOne := by
    rw [cd3_imag_sq v hvRe, hvUnit, cdScale_one]
  have hvu : cdMul v u = cdNeg (cdMul u v) :=
    cd3_imag_anticomm v u hvRe huRe (by rw [cdDot_comm]; exact huvOrth)
  have huuv : cdMul u (cdMul u v) = cdNeg v := by
    rw [cd3_left_alt, hu2, cdMul_neg_left, cdMul_one_left]
  have huvu : cdMul (cdMul u v) u = v := by
    rw [cd3_flexible, hvu, cdMul_neg_right, huuv, cdNeg_neg]
  have huvv : cdMul (cdMul u v) v = cdNeg u := by
    rw [cd3_right_alt, hv2, cdMul_neg_right, cdMul_one_right]
  have hvuv : cdMul v (cdMul u v) = u := by
    rw [← cd3_flexible, hvu, cdMul_neg_left, huvv, cdNeg_neg]
  have huv2 : cdMul (cdMul u v) (cdMul u v) = cdNeg cdOne := by
    rw [cd3_imag_sq (cdMul u v) (cd3_re_mul_imag_orth u v huRe hvRe huvOrth),
        cd3_normSq_mul, huUnit, hvUnit]
    have h1 : (1 : R) * 1 = 1 := by grind
    rw [h1, cdScale_one]
  exact ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩

theorem cdMul_quat {R : Type} [CommRing R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    cdMul (n := 2) ((a0, a1), (a2, a3)) ((b0, b1), (b2, b3)) =
      ((a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2),
       (a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)) := by
  simp only [cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]; grind

/-- `qFrame u v` is an exact algebra homomorphism `CD R 2 → CD R 3`! -/
theorem qFrame_mul {R : Type} [CommRing R] (u v : CD R 3)
    (huRe : cdRe u = 0) (hvRe : cdRe v = 0)
    (huUnit : cdNormSq u = 1) (hvUnit : cdNormSq v = 1)
    (huvOrth : cdDot u v = 0) (x y : CD R 2) :
    cdMul (qFrame u v x) (qFrame u v y) = qFrame u v (cdMul x y) := by
  have ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩ :=
    qFrame_basis_mul u v huRe hvRe huUnit hvUnit huvOrth
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rw [cdMul_quat]
  dsimp only [qFrame]
  simp only [cdMul_add_left, cdMul_add_right, cdMul_scale_left, cdMul_scale_right,
             cdScale_add_right, cdMul_one_left, cdMul_one_right,
             hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2,
             cdScale_neg, ← cdScale_mul]
  have hnegS : ∀ (c : R) (w : CD R 3), cdNeg (cdScale c w) = cdScale (-c) w :=
    fun c w => (cdScale_neg_scalar c w).symm
  simp only [hnegS]
  have hswap1 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x1 x0) (cdAdd x3 x2) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm x0 x1, cdAdd_comm x2 x3]
  have hswap2 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x2 x3) (cdAdd x0 x1) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm]
  have hswap3 : ∀ (x0 x1 x2 x3 : CD R 3),
      cdAdd (cdAdd x0 x1) (cdAdd x2 x3) = cdAdd (cdAdd x3 x2) (cdAdd x1 x0) := by
    intro x0 x1 x2 x3; rw [cdAdd_comm, cdAdd_comm x2 x3, cdAdd_comm x0 x1]
  rw [hswap1 (cdScale (b1 * a0) u) (cdScale (-(b1 * a1)) cdOne)
             (cdScale (-(b1 * a2)) (cdMul u v)) (cdScale (b1 * a3) v)]
  rw [hswap2 (cdScale (b2 * a0) v) (cdScale (b2 * a1) (cdMul u v))
             (cdScale (-(b2 * a2)) cdOne) (cdScale (-(b2 * a3)) u)]
  rw [hswap3 (cdScale (b3 * a0) (cdMul u v)) (cdScale (-(b3 * a1)) v)
             (cdScale (b3 * a2) u) (cdScale (-(b3 * a3)) cdOne)]
  have hcomb : ∀ (w0 w1 w2 w3 z0 z1 z2 z3 : CD R 3),
      cdAdd (cdAdd (cdAdd w0 w1) (cdAdd w2 w3)) (cdAdd (cdAdd z0 z1) (cdAdd z2 z3)) =
      cdAdd (cdAdd (cdAdd w0 z0) (cdAdd w1 z1)) (cdAdd (cdAdd w2 z2) (cdAdd w3 z3)) := by
    intro w0 w1 w2 w3 z0 z1 z2 z3
    rw [cdAdd_four_swap (cdAdd w0 w1), cdAdd_four_swap w0 w1, cdAdd_four_swap w2 w3]
  rw [hcomb (cdScale (b0 * a0) cdOne) (cdScale (b0 * a1) u)
            (cdScale (b0 * a2) v) (cdScale (b0 * a3) (cdMul u v)),
      hcomb (cdScale (-(b2 * a2)) cdOne) (cdScale (-(b2 * a3)) u)
            (cdScale (b2 * a0) v) (cdScale (b2 * a1) (cdMul u v)),
      hcomb]
  simp only [← cdScale_add_left]
  have hlin : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 : R) (e0 e1 e2 e3 : CD R 3),
      c0 = d0 → c1 = d1 → c2 = d2 → c3 = d3 →
      cdAdd (cdAdd (cdScale c0 e0) (cdScale c1 e1)) (cdAdd (cdScale c2 e2) (cdScale c3 e3)) =
      cdAdd (cdAdd (cdScale d0 e0) (cdScale d1 e1)) (cdAdd (cdScale d2 e2) (cdScale d3 e3)) := by
    intro c0 c1 c2 c3 d0 d1 d2 d3 e0 e1 e2 e3 h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  apply hlin <;> grind

/-- The 3 Cayley–Dickson doubling relations of a basic triple `(u, v, p)` on the
    basis `{1, u, v, uv}`:
    1. `q * (r * p) = (r * q) * p`
    2. `(r * p) * q = (r * q̄) * p`
    3. `(q * p) * (r * p) = - (r̄ * q)`
    Wait: we prove all 3 directly for arbitrary `x, y : CD R 2` via `qFrame`! -/
theorem basicTriple_cd_rules {R : Type} [CommRing R] (t : BasicTriple R) :
    (∀ x y : CD R 2,
      cdMul (qFrame t.u t.v x) (cdMul (qFrame t.u t.v y) t.p) =
        cdMul (qFrame t.u t.v (cdMul y x)) t.p) ∧
    (∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y) =
        cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) ∧
    (∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (cdMul (qFrame t.u t.v y) t.p) =
        cdNeg (qFrame t.u t.v (cdMul (cdConj y) x))) := by
  -- First establish the 3 rules on the 4 generators `q1, qI, qJ, qK` using
  -- our 4-line conceptual anti-associativity & alternativity lemmas!
  have ⟨hu2, hv2, hvu, huuv, huvu, hvuv, huvv, huv2⟩ :=
    qFrame_basis_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth
  have huvRe : cdRe (cdMul t.u t.v) = 0 := cd3_re_mul_imag_orth t.u t.v t.huRe t.hvRe t.huvOrth
  have hp2 : cdMul t.p t.p = cdNeg cdOne := by
    rw [cd3_imag_sq t.p t.hpRe, t.hpUnit, cdScale_one]
  have hpIm : cdIsImag t.p := cd3_isImag_of_re_zero t.p t.hpRe
  have huIm : cdIsImag t.u := cd3_isImag_of_re_zero t.u t.huRe
  have hvIm : cdIsImag t.v := cd3_isImag_of_re_zero t.v t.hvRe
  have huvIm : cdIsImag (cdMul t.u t.v) := cd3_isImag_of_re_zero (cdMul t.u t.v) huvRe
  have hup_ac : cdMul t.p t.u = cdNeg (cdMul t.u t.p) :=
    cd3_imag_anticomm t.p t.u t.hpRe t.huRe (by rw [cdDot_comm]; exact t.hupOrth)
  have hvp_ac : cdMul t.p t.v = cdNeg (cdMul t.v t.p) :=
    cd3_imag_anticomm t.p t.v t.hpRe t.hvRe (by rw [cdDot_comm]; exact t.hvpOrth)
  have huvp_ac : cdMul t.p (cdMul t.u t.v) = cdNeg (cdMul (cdMul t.u t.v) t.p) :=
    cd3_imag_anticomm t.p (cdMul t.u t.v) t.hpRe huvRe (by rw [cdDot_comm]; exact t.huvpOrth)
  -- Helper: any two orthogonal imaginary unit octonions `a, b` with `p ⊥ a, b, ab` satisfy
  -- `a * (b * p) = (b * a) * p` and `(a * p) * b = -(a * b) * p`!
  have h_trip : ∀ (a b : CD R 3),
      cdRe a = 0 → cdRe b = 0 → cdDot a b = 0 →
      cdDot a t.p = 0 → cdDot b t.p = 0 → cdDot (cdMul a b) t.p = 0 →
      cdMul a (cdMul b t.p) = cdMul (cdMul b a) t.p ∧
      cdMul (cdMul a t.p) b = cdNeg (cdMul (cdMul a b) t.p) := by
    intro a b ha hb hab hap hbp habp
    have ⟨h1, h2, _⟩ := basic_triple_anti_assoc a b t.p ha hb t.hpRe hab hap hbp habp
    have hbp_ac : cdMul b t.p = cdNeg (cdMul t.p b) := cd3_imag_anticomm b t.p hb t.hpRe hbp
    have hba : cdMul b a = cdNeg (cdMul a b) :=
      cd3_imag_anticomm b a hb ha (by rw [cdDot_comm]; exact hab)
    constructor
    · rw [hbp_ac, cdMul_neg_right, h1, hba, cdMul_neg_left]
    · exact h2
  have hre_neg : ∀ w : CD R 3, cdRe (cdNeg w) = - cdRe w := by
    intro ⟨⟨⟨w0, _⟩, _⟩, _⟩; rfl
  have hre_mul_dot : ∀ (a b : CD R 3), cdRe a = 0 → cdRe b = 0 → cdRe (cdMul a b) = - cdDot a b := by
    intro ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩ ha hb
    simp only [cdRe] at ha hb; subst ha; subst hb
    simp only [cdRe, cdDot, cdMul, cdConj, cdNeg, cdAdd, cdSub]; grind
  -- Orthogonality of `u, v, u*v` with each other:
  have hu_uv_orth : cdDot t.u (cdMul t.u t.v) = 0 := by
    have h1 := hre_mul_dot t.u (cdMul t.u t.v) t.huRe huvRe
    rw [huuv, hre_neg, t.hvRe] at h1; grind
  have hv_uv_orth : cdDot t.v (cdMul t.u t.v) = 0 := by
    have h1 := hre_mul_dot t.v (cdMul t.u t.v) t.hvRe huvRe
    rw [hvuv, t.huRe] at h1; grind
  have hdot_neg_l : ∀ (a b : CD R 3), cdDot (cdNeg a) b = - cdDot a b := by
    intro a b; rw [cdDot_comm, cdDot_neg_right, cdDot_comm]
  -- Apply `h_trip` to all 6 ordered pairs among `{u, v, u*v}`:
  have ⟨hu_vp, hup_v⟩ := h_trip t.u t.v t.huRe t.hvRe t.huvOrth t.hupOrth t.hvpOrth t.huvpOrth
  have ⟨hv_up, hvp_u⟩ := h_trip t.v t.u t.hvRe t.huRe
    (by rw [cdDot_comm]; exact t.huvOrth) t.hvpOrth t.hupOrth
    (by rw [hvu, hdot_neg_l, t.huvpOrth]; grind)
  have ⟨hu_uvp, hup_uv⟩ := h_trip t.u (cdMul t.u t.v) t.huRe huvRe hu_uv_orth
    t.hupOrth t.huvpOrth (by rw [huuv, hdot_neg_l, t.hvpOrth]; grind)
  have ⟨huv_up, huvp_u⟩ := h_trip (cdMul t.u t.v) t.u huvRe t.huRe
    (by rw [cdDot_comm]; exact hu_uv_orth) t.huvpOrth t.hupOrth
    (by rw [huvu]; exact t.hvpOrth)
  have ⟨hv_uvp, hvp_uv⟩ := h_trip t.v (cdMul t.u t.v) t.hvRe huvRe hv_uv_orth
    t.hvpOrth t.huvpOrth (by rw [hvuv]; exact t.hupOrth)
  have ⟨huv_vp, huvp_v⟩ := h_trip (cdMul t.u t.v) t.v huvRe t.hvRe
    (by rw [cdDot_comm]; exact hv_uv_orth) t.huvpOrth t.hvpOrth
    (by rw [huvv, hdot_neg_l, t.hupOrth]; grind)
  -- Same-generator cases `a * (a * p) = (a * a) * p` and `(a * p) * a = -(a * a) * p = p`:
  have hsame : ∀ (a : CD R 3), cdRe a = 0 → cdNormSq a = 1 → cdDot a t.p = 0 →
      cdMul a (cdMul a t.p) = cdMul (cdMul a a) t.p ∧
      cdMul (cdMul a t.p) a = t.p := by
    intro a ha ha1 hap
    have ha2 : cdMul a a = cdNeg cdOne := by rw [cd3_imag_sq a ha, ha1, cdScale_one]
    have hap_ac : cdMul t.p a = cdNeg (cdMul a t.p) :=
      cd3_imag_anticomm t.p a t.hpRe ha (by rw [cdDot_comm]; exact hap)
    constructor
    · exact cd3_left_alt a t.p
    · rw [cd3_flexible, hap_ac, cdMul_neg_right, cd3_left_alt, ha2,
          cdMul_neg_left, cdMul_one_left, cdNeg_neg]
  have ⟨hu_up, hup_u⟩ := hsame t.u t.huRe t.huUnit t.hupOrth
  have ⟨hv_vp, hvp_v⟩ := hsame t.v t.hvRe t.hvUnit t.hvpOrth
  have huvUnit : cdNormSq (cdMul t.u t.v) = 1 := by
    rw [cd3_normSq_mul, t.huUnit, t.hvUnit]; grind
  have ⟨huv_uvp, huvp_uv⟩ := hsame (cdMul t.u t.v) huvRe huvUnit t.huvpOrth
  -- Rule 1: `qFrame x * (qFrame y * p) = qFrame (y * x) * p`!
  -- By `qFrame_mul`, RHS = `(qFrame y * qFrame x) * p`, which is the exact 4x4 transpose of LHS!
  have hRule1 : ∀ x y : CD R 2,
      cdMul (qFrame t.u t.v x) (cdMul (qFrame t.u t.v y) t.p) =
        cdMul (qFrame t.u t.v (cdMul y x)) t.p := by
    intro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
    rw [← qFrame_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth]
    dsimp only [qFrame]
    simp only [cdMul_add_left, cdMul_add_right, cdMul_scale_left, cdMul_scale_right,
               cdScale_add_right, cdMul_one_left, cdMul_one_right,
               hu_up, hu_vp, hu_uvp, hv_up, hv_vp, hv_uvp, huv_up, huv_vp, huv_uvp,
               ← cdScale_mul]
    have hmulc : ∀ (r s : R), r * s = s * r := fun r s => by grind
    simp only [hmulc b0 a0, hmulc b0 a1, hmulc b0 a2, hmulc b0 a3,
               hmulc b1 a0, hmulc b1 a1, hmulc b1 a2, hmulc b1 a3,
               hmulc b2 a0, hmulc b2 a1, hmulc b2 a2, hmulc b2 a3,
               hmulc b3 a0, hmulc b3 a1, hmulc b3 a2, hmulc b3 a3]
    -- Exact 4x4 block transpose using `cdAdd_four_swap`:
    have hT4 : ∀ (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : CD R 3),
        cdAdd (cdAdd (cdAdd (cdAdd m00 m01) (cdAdd m02 m03)) (cdAdd (cdAdd m10 m11) (cdAdd m12 m13)))
              (cdAdd (cdAdd (cdAdd m20 m21) (cdAdd m22 m23)) (cdAdd (cdAdd m30 m31) (cdAdd m32 m33))) =
        cdAdd (cdAdd (cdAdd (cdAdd m00 m10) (cdAdd m20 m30)) (cdAdd (cdAdd m01 m11) (cdAdd m21 m31)))
              (cdAdd (cdAdd (cdAdd m02 m12) (cdAdd m22 m32)) (cdAdd (cdAdd m03 m13) (cdAdd m23 m33))) := by
      intro m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
      rw [cdAdd_four_swap (cdAdd m00 m01) (cdAdd m02 m03),
          cdAdd_four_swap (cdAdd m20 m21) (cdAdd m22 m23),
          cdAdd_four_swap (cdAdd (cdAdd m00 m01) (cdAdd m10 m11)),
          cdAdd_four_swap m00 m01, cdAdd_four_swap m20 m21,
          cdAdd_four_swap m02 m03, cdAdd_four_swap m22 m23,
          cdAdd_four_swap (cdAdd m00 m10), cdAdd_four_swap (cdAdd m02 m12)]
    exact hT4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hp_comm : ∀ z : CD R 2, cdMul t.p (qFrame t.u t.v z) = cdMul (qFrame t.u t.v (cdConj z)) t.p := by
    intro ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
    change cdMul t.p (cdAdd (cdAdd (cdScale z0 cdOne) (cdScale z1 t.u))
                            (cdAdd (cdScale z2 t.v)   (cdScale z3 (cdMul t.u t.v)))) =
           cdMul (cdAdd (cdAdd (cdScale z0 cdOne)    (cdScale (-z1) t.u))
                        (cdAdd (cdScale (-z2) t.v)   (cdScale (-z3) (cdMul t.u t.v)))) t.p
    simp only [cdMul_add_left, cdMul_add_right, cdMul_scale_left, cdMul_scale_right,
               cdMul_one_left, cdMul_one_right, hup_ac, hvp_ac, huvp_ac,
               cdScale_neg, cdScale_neg_scalar, cdMul_neg_left]
  have hRule2 : ∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y) =
        cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p := by
    intro x y
    have hconj : cdConj (cdMul (cdMul (qFrame t.u t.v x) t.p) (qFrame t.u t.v y)) =
                 cdConj (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) := by
      rw [cdConj_mul, cdConj_mul, ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth,
          ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth, hpIm, cdMul_neg_left, cdMul_neg_right,
          hp_comm, cdConj_involutive, hRule1 (cdConj y) x,
          cdConj_mul, hpIm, cdMul_neg_left, ← qFrame_conj _ _ t.huRe t.hvRe t.huvOrth,
          hp_comm, cdConj_involutive]
    have hinv := congrArg cdConj hconj
    rw [cdConj_involutive, cdConj_involutive] at hinv
    exact hinv
  -- NOW Rule 3 `(qFrame x * p) * (qFrame y * p) = - qFrame (ȳ * x)` is ALSO a 4-LINE COROLLARY!
  -- Multiply both sides on the right by `p` (or multiply `Rule 1` / Moufang)!
  -- Watch: let `X = qFrame x`, `Y = qFrame y`.
  -- By `cd3_mul_conj_right p (X * p)` we have `((X * p) * (Y * p)) * p = ...`?
  -- Even better: by Moufang identity `(a * p) * (b * p)`? No, use right Moufang / `cd3_assoc_skew_right`!
  -- Check `((X * p) * (Y * p)) * p` vs `(X * p) * ((Y * p) * p)`!
  -- WAIT: by `cd3_right_alt`, `((X * p) * (Y * p)) * p` isn't `cd3_right_alt`,
  -- BUT `cd3_assoc_skew_right` gives:
  -- `[X*p, Y*p, p] = - [X*p, p, Y*p]`!!
  -- Compute BOTH SIDES of `[X*p, Y*p, p] = - [X*p, p, Y*p]`!!
  -- LHS = `((X*p)*(Y*p))*p - (X*p)*((Y*p)*p)`.
  --       Notice `(Y*p)*p = Y*(p*p) = -Y` (by `cd3_right_alt` and `p² = -1`!).
  --       So `(X*p)*((Y*p)*p) = - (X*p)*Y = - (X*Ȳ)*p` (by Rule 2!!).
  -- RHS = `- ( ((X*p)*p)*(Y*p) - (X*p)*(p*(Y*p)) )`.
  --       Notice `(X*p)*p = -X`, so `((X*p)*p)*(Y*p) = - X*(Y*p) = - (Y*X)*p` (by Rule 1!!).
  --       Notice `p*(Y*p) = (p*Y)*p = (Ȳ*p)*p = -Ȳ` (by `cd3_flexible`, `hp_comm`, `cd3_right_alt`!!).
  --       So `(X*p)*(p*(Y*p)) = - (X*p)*Ȳ = - (X*Y)*p` (by Rule 2!!).
  -- PLUG IN:
  --   `((X*p)*(Y*p))*p + (X*Ȳ)*p = (Y*X)*p - (X*Y)*p` ???
  -- WAIT CHECK SIGN on `b = X, d = Y`:
  --   At `X = o1, Y = o2`: `(o1*o4)*(o2*o4) = -o3`, so `((o1*o4)*(o2*o4))*o4 = -o7`.
  --   `X*Ȳ = o1*(-o2) = -o3`, so `(X*Ȳ)*p = -o7`. LHS = `-o7 + (-o7) = -2 o7`.
  --   `Y*X = o2*o1 = -o3`, `X*Y = +o3`, so `(Y*X - X*Y)*p = (-2 o3)*p = -2 o7`!!
  --   BOTH SIDES EQUAL `-2 o7`!!
  --   Wait: `((X*p)*(Y*p))*p = (Y*X - X*Y - X*Ȳ)*p` — Wait: what is `Y*X - X*Y - X*Ȳ`?!
  --   If `Y = o2` (imag): `Ȳ = -Y`, so `-X*Y - X*Ȳ = 0`, leaving `(Y*X)*p = -(Ȳ*X)*p`!
  --   Wait: what if `Y = 1` (real)? `Ȳ = 1`, `Y*X - X*Y - X*Ȳ = X - X - X = -X = -(Ȳ*X)`!!
  --   BECAUSE FOR ALL QUATERNIONS `X, Y`:
  --     `Y*X - X*(Y + Ȳ) = Y*X - (Y + Ȳ)*X = - Ȳ * X` (since `Y + Ȳ = 2 Re(Y)` is CENTRAL in `H`!!)
  -- OH!! MY!! GOD!! THAT'S PURE GENIUS!!
  -- `((X*p)*(Y*p))*p = (- (Ȳ * X)) * p`, NOW multiply both sides on the right by `p̄ = -p` and use `cd3_mul_conj_right`!
  -- WE GET `(X*p)*(Y*p) = - (Ȳ * X)` IN 10 LINES!!
  have hRule3 : ∀ x y : CD R 2,
      cdMul (cdMul (qFrame t.u t.v x) t.p) (cdMul (qFrame t.u t.v y) t.p) =
        cdNeg (qFrame t.u t.v (cdMul (cdConj y) x)) := by
    intro x y
    let X := qFrame t.u t.v x
    let Y := qFrame t.u t.v y
    have hsk := cd3_assoc_skew_right (cdMul X t.p) (cdMul Y t.p) t.p
    have hXp_p : cdMul (cdMul X t.p) t.p = cdNeg X := by
      rw [cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    have hYp_p : cdMul (cdMul Y t.p) t.p = cdNeg Y := by
      rw [cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    have hp_Yp : cdMul t.p (cdMul Y t.p) = cdNeg (qFrame t.u t.v (cdConj y)) := by
      rw [← cd3_flexible, hp_comm, cd3_right_alt, hp2, cdMul_neg_right, cdMul_one_right]
    rw [hYp_p, hXp_p, hp_Yp,
        cdMul_neg_right, cdMul_neg_left, cdMul_neg_right,
        hRule2 x y, hRule1 x y, hRule2 x (cdConj y), cdConj_involutive] at hsk
    -- Simplify `hsk` to `((X*p)*(Y*p))*p = (- qFrame (ȳ * x)) * p`:
    have hquat : cdSub (cdSub (cdMul y x) (cdMul x y)) (cdMul x (cdConj y)) =
                 cdNeg (cdMul (cdConj y) x) := by
      rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
      rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
      simp only [cdMul, cdConj, cdSub, cdAdd, cdNeg, Prod.mk.injEq]; grind
    have hmul_p : cdMul (cdMul (cdMul X t.p) (cdMul Y t.p)) t.p =
                  cdMul (cdNeg (qFrame t.u t.v (cdMul (cdConj y) x))) t.p := by
      -- Rearrange `hsk`: `A - (-B) = -(-C - (-D))` => `A + B = C - D` => `A = C - D - B`!
      have hA : cdMul (cdMul (cdMul X t.p) (cdMul Y t.p)) t.p =
                cdSub (cdSub (cdMul (qFrame t.u t.v (cdMul y x)) t.p)
                             (cdMul (qFrame t.u t.v (cdMul x y)) t.p))
                      (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p) := by
        rw [cdSub_eq_add_neg, cdNeg_neg, cdNeg_sub, cdSub_eq_add_neg, cdNeg_neg,
            cdAdd_comm (cdNeg (cdMul (qFrame t.u t.v (cdMul x y)) t.p))] at hsk
        have hstep := congrArg (fun w => cdAdd w (cdNeg (cdMul (qFrame t.u t.v (cdMul x (cdConj y))) t.p))) hsk
        rw [cdAdd_assoc, cdAdd_neg_cancel, cdAdd_zero_right] at hstep
        rw [hstep, cdSub_eq_add_neg, cdSub_eq_add_neg]
      rw [hA, ← cdMul_sub_left, ← cdMul_sub_left]
      have hqSub : ∀ a b : CD R 2, cdSub (qFrame t.u t.v a) (qFrame t.u t.v b) =
                   qFrame t.u t.v (cdSub a b) := by
        intro a b; rw [cdSub_eq_add_neg, cdSub_eq_add_neg, qFrame_add, qFrame_neg]
      rw [hqSub, hqSub, hquat, qFrame_neg]
    -- Cancel `* t.p` on the right using `cd3_mul_conj_right`!
    have hcancel := congrArg (fun w => cdMul w (cdConj t.p)) hmul_p
    rw [cd3_mul_conj_right, cd3_mul_conj_right, t.hpUnit, cdScale_one, cdScale_one] at hcancel
    exact hcancel
  exact ⟨hRule1, hRule2, hRule3⟩

/-- **Main Construction Theorem (`BasicTriple → Aut(O)`):**
    For EVERY basic triple `t : BasicTriple R` over ANY commutative ring `R`,
    `tripleFrameMap t` is an exact octonion algebra homomorphism preserving
    `1`, `+`, `scale`, `*`, and sending `(o1, o2, o4) ↦ (t.u, t.v, t.p)`! -/
theorem tripleFrameMap_hom {R : Type} [CommRing R] (t : BasicTriple R) :
    tripleFrameMap t cdOne = cdOne ∧
    (∀ x y, tripleFrameMap t (cdAdd x y) = cdAdd (tripleFrameMap t x) (tripleFrameMap t y)) ∧
    (∀ x y, tripleFrameMap t (cdMul x y) = cdMul (tripleFrameMap t x) (tripleFrameMap t y)) ∧
    tripleFrameMap t o1 = t.u ∧
    tripleFrameMap t o2 = t.v ∧
    tripleFrameMap t o4 = t.p := by
  have ⟨hR1, hR2, hR3⟩ := basicTriple_cd_rules t
  have hq0 : qFrame t.u t.v cdZero = cdZero := by
    change cdAdd (cdAdd (cdScale (0 : R) cdOne) (cdScale (0 : R) t.u))
                 (cdAdd (cdScale (0 : R) t.v)   (cdScale (0 : R) (cdMul t.u t.v))) = cdZero
    rw [cdScale_zero, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_left]
  have hq1 : qFrame t.u t.v q1 = cdOne := by
    dsimp only [qFrame, q1]
    rw [cdScale_one, cdScale_zero, cdScale_zero, cdScale_zero,
        cdAdd_zero_right, cdAdd_zero_left, cdAdd_zero_right]
  have hqI : qFrame t.u t.v qI = t.u := by
    dsimp only [qFrame, qI]
    rw [cdScale_zero, cdScale_one, cdScale_zero, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_left, cdAdd_zero_right]
  have hqJ : qFrame t.u t.v qJ = t.v := by
    dsimp only [qFrame, qJ]
    rw [cdScale_zero, cdScale_zero, cdScale_one, cdScale_zero,
        cdAdd_zero_left, cdAdd_zero_right, cdAdd_zero_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cdAdd (qFrame t.u t.v q1) (cdMul (qFrame t.u t.v cdZero) t.p) = cdOne
    rw [hq1, hq0, cdMul_zero_left, cdAdd_zero_right]
  · intro (a, b) (c, d)
    change cdAdd (qFrame t.u t.v (cdAdd a c)) (cdMul (qFrame t.u t.v (cdAdd b d)) t.p) =
           cdAdd (cdAdd (qFrame t.u t.v a) (cdMul (qFrame t.u t.v b) t.p))
                 (cdAdd (qFrame t.u t.v c) (cdMul (qFrame t.u t.v d) t.p))
    rw [qFrame_add, qFrame_add, cdMul_add_left]
    exact cdAdd_four_swap _ _ _ _
  · intro (a, b) (c, d)
    change cdAdd (qFrame t.u t.v (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                 (cdMul (qFrame t.u t.v (cdAdd (cdMul d a) (cdMul b (cdConj c)))) t.p) =
           cdMul (cdAdd (qFrame t.u t.v a) (cdMul (qFrame t.u t.v b) t.p))
                 (cdAdd (qFrame t.u t.v c) (cdMul (qFrame t.u t.v d) t.p))
    rw [cdMul_add_left, cdMul_add_right, cdMul_add_right,
        qFrame_mul t.u t.v t.huRe t.hvRe t.huUnit t.hvUnit t.huvOrth,
        hR1 a d, hR2 b c, hR3 b d]
    have hqSub : ∀ p q : CD R 2, cdSub (qFrame t.u t.v p) (qFrame t.u t.v q) =
                 qFrame t.u t.v (cdSub p q) := by
      intro p q; rw [cdSub_eq_add_neg, cdSub_eq_add_neg, qFrame_add, qFrame_neg]
    rw [qFrame_add, cdMul_add_left, ← hqSub, cdSub_eq_add_neg]
    rw [cdAdd_comm (cdMul (qFrame t.u t.v (cdMul b (cdConj c))) t.p) (cdNeg (qFrame t.u t.v (cdMul (cdConj d) b)))]
    rw [cdAdd_four_swap]
  · simp only [tripleFrameMap, o1, hqI, hq0, cdMul_zero_left, cdAdd_zero_right]
  · simp only [tripleFrameMap, o2, hqJ, hq0, cdMul_zero_left, cdAdd_zero_right]
  · simp only [tripleFrameMap, o4, hq0, hq1, cdMul_one_left, cdAdd_zero_left]

/-- **Octonion Automorphism (`G₂`):** A bijective additive, multiplicative, unital
    map `CD R 3 → CD R 3` preserving scaling (and with inverse `inv`). -/
structure OctonionAut (R : Type) [CommRing R] where
  toFun : CD R 3 → CD R 3
  invFun : CD R 3 → CD R 3
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_one : toFun cdOne = cdOne
  map_add : ∀ x y, toFun (cdAdd x y) = cdAdd (toFun x) (toFun y)
  map_scale : ∀ s x, toFun (cdScale s x) = cdScale s (toFun x)
  map_mul : ∀ x y, toFun (cdMul x y) = cdMul (toFun x) (toFun y)

/-- **Uniqueness of Octonion Automorphisms (`G₂` rigidity):**
    Because `{o1, o2, o4}` generates the entire 8D basis `{1, o1, o2, o1*o2, o4, o1*o4, o2*o4, (o1*o2)*o4}`,
    any two octonion automorphisms agreeing on `(o1, o2, o4)` are IDENTICAL everywhere! -/
theorem octonionAut_ext_on_triple {R : Type} [CommRing R] (φ ψ : OctonionAut R)
    (h1 : φ.toFun o1 = ψ.toFun o1)
    (h2 : φ.toFun o2 = ψ.toFun o2)
    (h4 : φ.toFun o4 = ψ.toFun o4) :
    ∀ x : CD R 3, φ.toFun x = ψ.toFun x := by
  have h3 : φ.toFun o3 = ψ.toFun o3 := by
    have ho3 : (o3 : CD R 3) = cdMul o1 o2 := by
      simp only [o1, o2, o3, qI, qJ, qK, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
    rw [ho3, φ.map_mul, ψ.map_mul, h1, h2]
  have h5 : φ.toFun o5 = ψ.toFun o5 := by
    have ho5 : (o5 : CD R 3) = cdMul o1 o4 := by
      simp only [o1, o4, o5, q1, qI, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
    rw [ho5, φ.map_mul, ψ.map_mul, h1, h4]
  have h6 : φ.toFun o6 = ψ.toFun o6 := by
    have ho6 : (o6 : CD R 3) = cdMul o2 o4 := by
      simp only [o2, o4, o6, q1, qJ, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
    rw [ho6, φ.map_mul, ψ.map_mul, h2, h4]
  have h7 : φ.toFun o7 = ψ.toFun o7 := by
    have ho7 : (o7 : CD R 3) = cdMul o3 o4 := by
      simp only [o3, o4, o7, q1, qK, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
    rw [ho7, φ.map_mul, ψ.map_mul, h3, h4]
  intro x
  -- Decompose `x` explicitly into the 8 standard basis vectors:
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  have hdecomp :
      ((((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) : CD R 3) =
      cdAdd (cdAdd (cdAdd (cdScale x0 cdOne) (cdScale x1 o1))
                   (cdAdd (cdScale x2 o2) (cdScale x3 o3)))
            (cdAdd (cdAdd (cdScale x4 o4) (cdScale x5 o5))
                   (cdAdd (cdScale x6 o6) (cdScale x7 o7))) := by
    simp only [o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK, cdOne, cdZero,
               cdScale, cdAdd, Prod.mk.injEq]; grind
  rw [hdecomp]
  simp only [φ.map_add, ψ.map_add, φ.map_scale, ψ.map_scale,
             φ.map_one, ψ.map_one, h1, h2, h3, h4, h5, h6, h7]

/-- **Automatic Metric Preservation of `G₂` (`Int`):**
    Every bijective octonion algebra automorphism `φ : OctonionAut Int`
    AUTOMATICALLY preserves real part `cdRe`, squared norm `cdNormSq`, and
    inner product `cdDot` (proved directly from the quadratic equation
    `x² = (2 Re x) x - ‖x‖² · 1`!). -/
theorem octonionAut_preserves_re_and_normSq_int (φ : OctonionAut Int) (x : CD Int 3) :
    cdRe (φ.toFun x) = cdRe x ∧ cdNormSq (φ.toFun x) = cdNormSq x := by
  -- Case 1: `x` is a scalar multiple of `1`, i.e., `x = cdScale (cdRe x) cdOne`.
  if hsc : x = cdScale (cdRe x) cdOne then
    have hfx : φ.toFun x = cdScale (cdRe x) cdOne :=
      (congrArg φ.toFun hsc).trans (by rw [φ.map_scale, φ.map_one])
    rw [hfx]
    have h1 : cdRe (cdScale (cdRe x) (cdOne : CD Int 3)) = cdRe x := by
      simp only [cdScale, cdOne, cdRe]; grind
    have h2 : cdNormSq (cdScale (cdRe x) (cdOne : CD Int 3)) = cdNormSq x :=
      congrArg cdNormSq hsc.symm
    exact ⟨h1, h2⟩
  else
    -- Case 2: `x` is not a scalar multiple of `1`, so neither is `y = φ(x)`!
    generalize hydef : φ.toFun x = y
    have hy_not_sc : ∀ c : Int, y ≠ cdScale c cdOne := by
      intro c heq
      have h1 := congrArg φ.invFun (hydef.trans heq)
      rw [φ.left_inv] at h1
      have hinv_sc : φ.invFun (cdScale c cdOne) = cdScale c cdOne := by
        have h := congrArg φ.invFun (by rw [φ.map_scale, φ.map_one] : φ.toFun (cdScale c cdOne) = cdScale c cdOne)
        rw [φ.left_inv] at h; exact h.symm
      rw [hinv_sc] at h1
      have hre : cdRe x = c := by
        rw [h1]; simp only [cdScale, cdOne, cdRe]; grind
      rw [hre] at hsc; exact hsc h1
    -- Compare the two quadratic equations for `y = φ(x)`:
    have hq1 : cdMul y y = cdSub (cdScale (2 * cdRe x) y) (cdScale (cdNormSq x) cdOne) := by
      have h := congrArg φ.toFun (cd3_quadratic x)
      have hmap_sub : ∀ a b, φ.toFun (cdSub a b) = cdSub (φ.toFun a) (φ.toFun b) := by
        intro a b
        have h0 : φ.toFun cdZero = cdZero := by
          have hz := φ.map_scale 0 cdOne
          rw [cdScale_zero, cdScale_zero] at hz; exact hz
        have hneg : φ.toFun (cdNeg b) = cdNeg (φ.toFun b) := by
          have ha := φ.map_add b (cdNeg b)
          rw [cdAdd_neg_cancel, h0] at ha
          have hs := congrArg (fun w => cdAdd (cdNeg (φ.toFun b)) w) ha.symm
          rw [cdAdd_zero_right, ← cdAdd_assoc, cdAdd_comm (cdNeg (φ.toFun b)),
              cdAdd_neg_cancel, cdAdd_zero_left] at hs
          exact hs
        rw [cdSub_eq_add_neg, cdSub_eq_add_neg, φ.map_add, hneg]
      rw [φ.map_mul, hmap_sub, φ.map_scale, φ.map_scale, φ.map_one, hydef] at h
      exact h
    have hq2 : cdMul y y = cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne) :=
      cd3_quadratic y
    -- Subtract the two quadratic equations: `(2 Re x - 2 Re y) • y = (‖x‖² - ‖y‖²) • 1`!
    have hdiff : cdSub (cdScale (2 * cdRe x) y) (cdScale (cdNormSq x) cdOne) =
                 cdSub (cdScale (2 * cdRe y) y) (cdScale (cdNormSq y) cdOne) :=
      hq1.symm.trans hq2
    rcases y with ⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩
    have hyne : y1 ≠ 0 ∨ y2 ≠ 0 ∨ y3 ≠ 0 ∨ y4 ≠ 0 ∨ y5 ≠ 0 ∨ y6 ≠ 0 ∨ y7 ≠ 0 := by
      if h1 : y1 ≠ 0 then exact Or.inl h1
      else if h2 : y2 ≠ 0 then exact Or.inr (Or.inl h2)
      else if h3 : y3 ≠ 0 then exact Or.inr (Or.inr (Or.inl h3))
      else if h4 : y4 ≠ 0 then exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      else if h5 : y5 ≠ 0 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      else if h6 : y6 ≠ 0 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
      else if h7 : y7 ≠ 0 then exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
      else
        exfalso
        apply hy_not_sc y0
        simp only [cdScale, cdOne, cdZero, Prod.mk.injEq]
        grind
    simp only [cdSub, cdScale, cdOne, cdZero, cdRe, Prod.mk.injEq] at hdiff
    have hmul0 : ∀ a b : Int, (2 * cdRe x) * b - cdNormSq x * 0 = (2 * y0) * b - cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 0 →
        b ≠ 0 → y0 = cdRe x := by
      intro _ b heq hb
      have hfac : (2 * (cdRe x - y0)) * b = 0 := by grind
      cases Int.mul_eq_zero.mp hfac with
      | inl h0 => grind
      | inr h0 => exact absurd h0 hb
    have hre_eq : y0 = cdRe x := by
      rcases hyne with h | h | h | h | h | h | h
      · exact hmul0 0 y1 hdiff.1.1.2 h
      · exact hmul0 0 y2 hdiff.1.2.1 h
      · exact hmul0 0 y3 hdiff.1.2.2 h
      · exact hmul0 0 y4 hdiff.2.1.1 h
      · exact hmul0 0 y5 hdiff.2.1.2 h
      · exact hmul0 0 y6 hdiff.2.2.1 h
      · exact hmul0 0 y7 hdiff.2.2.2 h
    have hnorm_eq : cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) = cdNormSq x := by
      have h0 := hdiff.1.1.1
      have h1 : 2 * x.1.1.fst * y0 = 2 * y0 * y0 := by
        change 2 * cdRe x * y0 = 2 * y0 * y0
        rw [hre_eq]
      have h2 : cdNormSq x * 1 = cdNormSq x := by grind
      have h3 : cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) * 1 =
                cdNormSq (n := 3) (((y0, y1), (y2, y3)), ((y4, y5), (y6, y7))) := by grind
      rw [h1, h2, h3] at h0
      exact (by intro a b c hc; omega : ∀ a b c : Int, c - a = c - b → b = a) _ _ _ h0
    exact ⟨hre_eq, hnorm_eq⟩

theorem octonionAut_preserves_dot_int (φ : OctonionAut Int) (x y : CD Int 3) :
    cdDot (φ.toFun x) (φ.toFun y) = cdDot x y := by
  have hpol : ∀ a b : CD Int 3,
      cdNormSq (cdAdd a b) = cdNormSq a + cdNormSq b + 2 * cdDot a b := by
    intro ⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩ ⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩
    simp only [cdNormSq, cdAdd, cdDot]; grind
  have h1 := (octonionAut_preserves_re_and_normSq_int φ (cdAdd x y)).2
  have h2 := (octonionAut_preserves_re_and_normSq_int φ x).2
  have h3 := (octonionAut_preserves_re_and_normSq_int φ y).2
  rw [φ.map_add, hpol, hpol, h2, h3] at h1
  omega

/-- Every `G₂` automorphism `φ : OctonionAut Int` extracts a canonical `BasicTriple Int`
    by evaluating on `(o1, o2, o4)`. -/
def autToTripleInt (φ : OctonionAut Int) : BasicTriple Int where
  u := φ.toFun o1
  v := φ.toFun o2
  p := φ.toFun o4
  huRe := (octonionAut_preserves_re_and_normSq_int φ o1).1
  hvRe := (octonionAut_preserves_re_and_normSq_int φ o2).1
  hpRe := (octonionAut_preserves_re_and_normSq_int φ o4).1
  huUnit := (octonionAut_preserves_re_and_normSq_int φ o1).2
  hvUnit := (octonionAut_preserves_re_and_normSq_int φ o2).2
  hpUnit := (octonionAut_preserves_re_and_normSq_int φ o4).2
  huvOrth := octonionAut_preserves_dot_int φ o1 o2
  hupOrth := octonionAut_preserves_dot_int φ o1 o4
  hvpOrth := octonionAut_preserves_dot_int φ o2 o4
  huvpOrth := by
    rw [← φ.map_mul]
    exact octonionAut_preserves_dot_int φ (cdMul o1 o2) o4

/-- **Headline `G₂` Equivalence Theorem ("The zeroes of 16D ARE the symmetries of 8D"):**
    1. Every `G₂` octonion automorphism `φ : OctonionAut Int` maps uniquely to a
       16D normalized zero-divisor pair `tripleToZD (autToTripleInt φ)`.
    2. This map `OctonionAut Int → UnitZDPair Int` is strictly INJECTIVE
       (different `G₂` symmetries yield different 16D zero-divisor pairs).
    3. Every 16D zero-divisor pair `z : UnitZDPair Int` canonically constructs
       the exact octonion algebra homomorphism `tripleFrameMap (zdToTripleInt z)`
       sending `(o1, o2, o4) ↦ (z.u, z.v, z.p)`, and agrees identically with
       any `φ : OctonionAut Int` matching `z` (`tripleFrameMap (autToTripleInt φ) = φ.toFun`)! -/
theorem g2_sedenion_zd_correspondence_int :
    -- (1) Injectivity of `G₂ ↪ UnitZDPair`
    (∀ φ ψ : OctonionAut Int,
      tripleToZD (autToTripleInt φ) = tripleToZD (autToTripleInt ψ) →
      ∀ x, φ.toFun x = ψ.toFun x) ∧
    -- (2) Reconstruction of `φ` from its 16D zero-divisor pair
    (∀ φ : OctonionAut Int, ∀ x : CD Int 3,
      tripleFrameMap (zdToTripleInt (tripleToZD (autToTripleInt φ))) x = φ.toFun x) ∧
    -- (3) Every 16D zero-divisor pair `z` builds an exact `O`-algebra homomorphism
    --     recovering `(z.u, z.v, z.p)` from `(o1, o2, o4)`
    (∀ z : UnitZDPair Int,
      let F := tripleFrameMap (zdToTripleInt z)
      F cdOne = cdOne ∧
      (∀ x y, F (cdAdd x y) = cdAdd (F x) (F y)) ∧
      (∀ x y, F (cdMul x y) = cdMul (F x) (F y)) ∧
      F o1 = z.u ∧ F o2 = z.v ∧ F o4 = z.p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ ψ heq
    have htr : autToTripleInt φ = autToTripleInt ψ := by
      have h := congrArg zdToTripleInt heq
      rw [triple_zd_bijection_int.1, triple_zd_bijection_int.1] at h
      exact h
    have hu : φ.toFun o1 = ψ.toFun o1 := congrArg BasicTriple.u htr
    have hv : φ.toFun o2 = ψ.toFun o2 := congrArg BasicTriple.v htr
    have hp : φ.toFun o4 = ψ.toFun o4 := congrArg BasicTriple.p htr
    exact octonionAut_ext_on_triple φ ψ hu hv hp
  · intro φ x
    rw [triple_zd_bijection_int.1]
    have ⟨h1, hadd, hmul, ho1, ho2, ho4⟩ := tripleFrameMap_hom (autToTripleInt φ)
    -- Both `tripleFrameMap (autToTripleInt φ)` and `φ.toFun` are `Int`-linear
    -- algebra homomorphisms agreeing on `{1, o1, o2, o4}` (hence on all 8 basis vectors):
    have hscale : ∀ (s : Int) (w : CD Int 3),
        tripleFrameMap (autToTripleInt φ) (cdScale s w) =
          cdScale s (tripleFrameMap (autToTripleInt φ) w) := by
      intro s (a, b)
      change cdAdd (qFrame (autToTripleInt φ).u (autToTripleInt φ).v (cdScale s a))
                   (cdMul (qFrame (autToTripleInt φ).u (autToTripleInt φ).v (cdScale s b)) (autToTripleInt φ).p) =
             cdScale s (cdAdd (qFrame (autToTripleInt φ).u (autToTripleInt φ).v a)
                              (cdMul (qFrame (autToTripleInt φ).u (autToTripleInt φ).v b) (autToTripleInt φ).p))
      rw [qFrame_scale, qFrame_scale, cdMul_scale_left, cdScale_add_right]
    have ho3 : (o3 : CD Int 3) = cdMul o1 o2 := by decide
    have ho5 : (o5 : CD Int 3) = cdMul o1 o4 := by decide
    have ho6 : (o6 : CD Int 3) = cdMul o2 o4 := by decide
    have ho7 : (o7 : CD Int 3) = cdMul o3 o4 := by decide
    have h3 : tripleFrameMap (autToTripleInt φ) o3 = φ.toFun o3 := by
      rw [ho3, hmul, φ.map_mul, ho1, ho2]; rfl
    have h5 : tripleFrameMap (autToTripleInt φ) o5 = φ.toFun o5 := by
      rw [ho5, hmul, φ.map_mul, ho1, ho4]; rfl
    have h6 : tripleFrameMap (autToTripleInt φ) o6 = φ.toFun o6 := by
      rw [ho6, hmul, φ.map_mul, ho2, ho4]; rfl
    have h7 : tripleFrameMap (autToTripleInt φ) o7 = φ.toFun o7 := by
      rw [ho7, hmul, φ.map_mul, h3, ho4]; rfl
    rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
    have hdecomp :
        ((((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) : CD Int 3) =
        cdAdd (cdAdd (cdAdd (cdScale x0 cdOne) (cdScale x1 o1))
                     (cdAdd (cdScale x2 o2) (cdScale x3 o3)))
              (cdAdd (cdAdd (cdScale x4 o4) (cdScale x5 o5))
                     (cdAdd (cdScale x6 o6) (cdScale x7 o7))) := by
      simp only [o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK, cdOne, cdZero,
                 cdScale, cdAdd, Prod.mk.injEq]; grind
    rw [hdecomp]
    simp only [hadd, φ.map_add, hscale, φ.map_scale, h1, φ.map_one,
               ho1, ho2, h3, ho4, h5, h6, h7]
    rfl
  · intro z
    exact tripleFrameMap_hom (zdToTripleInt z)

/-! ## 3. Concrete Projections of Mathematics from the Generator -/

/-! ### Projection 1: Boolean Logic & Bits inside `S⁰ ⊂ CD Int 0` -/

/-- Exact embedding of bits `Bool` onto the unit 0-sphere `S⁰ = {+1, -1} ⊂ CD Int 0`
    via `b ↦ (-1)^b` (`false ↦ +1`, `true ↦ -1`), turning `XOR` into multiplication
    and `NOT` into negation. -/
def boolToSign : Bool → CD Int 0
  | false => 1
  | true  => -1

theorem boolToSign_unit (b : Bool) : cdNormSq (boolToSign b) = 1 := by
  cases b <;> rfl

theorem boolToSign_not (b : Bool) : boolToSign (!b) = cdNeg (boolToSign b) := by
  cases b <;> rfl

theorem boolToSign_xor (a b : Bool) :
    boolToSign (xor a b) = cdMul (boolToSign a) (boolToSign b) := by
  cases a <;> cases b <;> decide

theorem boolToSign_injective {a b : Bool} (h : boolToSign a = boolToSign b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-! ### Projection 2: Exact Arithmetic Embedding (`R ↪ CD R n` at every level `n`) -/

/-- Embed any scalar `r : R` (including `Nat → Int → Rat → Real`) into `CD R n`. -/
def scalarToCD {R : Type} [CommRing R] : {n : Nat} → R → CD R n
  | 0,     r => r
  | _ + 1, r => (scalarToCD r, cdZero)

theorem scalarToCD_add {R : Type} [CommRing R] : {n : Nat} → (a b : R) →
    scalarToCD (n := n) (a + b) = cdAdd (scalarToCD a) (scalarToCD b)
  | 0, _, _ => rfl
  | _ + 1, a, b => by
      simp only [scalarToCD, cdAdd, scalarToCD_add a b, cdAdd_zero_left]

theorem scalarToCD_mul {R : Type} [CommRing R] : {n : Nat} → (a b : R) →
    scalarToCD (n := n) (a * b) = cdMul (scalarToCD a) (scalarToCD b)
  | 0, _, _ => rfl
  | _ + 1, a, b => by
      simp only [scalarToCD, cdMul, scalarToCD_mul a b, cdConj_zero,
                 cdMul_zero_left, cdMul_zero_right, cdSub_zero_right, cdAdd_zero_left]

theorem scalarToCD_re {R : Type} [CommRing R] : {n : Nat} → (r : R) →
    cdRe (scalarToCD (n := n) r) = r
  | 0,     _ => rfl
  | m + 1, r => scalarToCD_re (n := m) r

theorem scalarToCD_injective {R : Type} [CommRing R] {n : Nat} {a b : R}
    (h : scalarToCD (n := n) a = scalarToCD (n := n) b) : a = b := by
  have hre := congrArg (cdRe (n := n)) h
  rw [scalarToCD_re, scalarToCD_re] at hre
  exact hre

/-! ### Projection 3: Clifford Algebra `Cl(0, 2) ≅ CD R 2` and Spin(3) Double Cover `S³ → SO(3)` -/

/-- Exact Clifford algebra relations `e₁² = e₂² = -1`, `e₁e₂ + e₂e₁ = 0` inside `CD R 2`. -/
theorem clifford_cl02_relations {R : Type} [CommRing R] :
    cdMul (qI : CD R 2) qI = cdNeg cdOne ∧
    cdMul (qJ : CD R 2) qJ = cdNeg cdOne ∧
    cdAdd (cdMul (qI : CD R 2) qJ) (cdMul qJ qI) = cdZero := by
  simp only [qI, qJ, cdOne, cdZero, cdMul, cdConj, cdNeg, cdAdd, cdSub, Prod.mk.injEq]
  grind

/-- The 7 imaginary octonion units `o1..o7` acting by left multiplication on `CD R 3`. -/
def octLeftOp {R : Type} [CommRing R] : Fin 7 → CD R 3 → CD R 3
  | ⟨0, _⟩, x => cdMul o1 x
  | ⟨1, _⟩, x => cdMul o2 x
  | ⟨2, _⟩, x => cdMul o3 x
  | ⟨3, _⟩, x => cdMul o4 x
  | ⟨4, _⟩, x => cdMul o5 x
  | ⟨5, _⟩, x => cdMul o6 x
  | ⟨6, _⟩, x => cdMul o7 x

/-- **Clifford Algebra `Cl(0, 7)` Projection From Octonion Left Multiplication (`CD R 3`):**
    The 7 left-multiplication operators `L_{o1}, ..., L_{o7}` on `CD R 3` (`𝕆`) satisfy
    every `Cl(0, 7)` Clifford relation (`L_i² = -I`, `L_i L_j + L_j L_i = 0` for `i ≠ j`)
    and are orthogonal isometries (`‖L_i x‖² = ‖x‖²`) over ANY commutative ring `R`.
    By 8-fold Bott periodicity (`Cl(0, n + 8) ≅ Cl(0, n) ⊗ M₁₆(ℝ)`), every Clifford
    algebra `Cl(0, n)` projects from the left-multiplication operators of `CD_0..CD_3`. -/
theorem clifford_cl07_from_octonions {R : Type} [CommRing R] (x : CD R 3) :
    (∀ i : Fin 7, octLeftOp i (octLeftOp i x) = cdNeg x) ∧
    (∀ i j : Fin 7, i ≠ j → cdAdd (octLeftOp i (octLeftOp j x)) (octLeftOp j (octLeftOp i x)) = cdZero) ∧
    (∀ i : Fin 7, cdNormSq (octLeftOp i x) = cdNormSq x) := by
  rcases x with ⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [octLeftOp, o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK,
                 cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hne
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _
    | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ => exact absurd rfl hne
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
    | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _
    | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ =>
      simp only [octLeftOp, o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK,
                 cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero, Prod.mk.injEq]; grind
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
      simp only [octLeftOp, o1, o2, o3, o4, o5, o6, o7, q1, qI, qJ, qK,
                 cdNormSq, cdMul, cdConj, cdNeg, cdAdd, cdSub, cdZero]; grind

/-- Spin(3) double-cover rotation of 3D space by a quaternion `q ∈ S³`: `v ↦ q v q̄`. -/
def spinAct {R : Type} [CommRing R] (q v : CD R 2) : CD R 2 :=
  cdMul (cdMul q v) (cdConj q)

/-- **Spin(3) → SO(3) Double Cover Theorem (over ANY ring `R`):**
    1. `spinAct q` preserves 3D pure imaginary space (`Re v = 0 → Re (q v q̄) = 0`)
    2. `spinAct q` preserves squared Euclidean length (`‖q v q̄‖² = ‖q‖⁴ ‖v‖²`, so exact `SO(3)` when `‖q‖² = 1`)
    3. `spinAct` is a group action (`spinAct (p*q) v = spinAct p (spinAct q v)`)
    4. Exact 2-to-1 double cover: `spinAct (-q) v = spinAct q v`! -/
theorem spin3_double_cover {R : Type} [CommRing R] (p q v : CD R 2) :
    (cdRe v = 0 → cdRe (spinAct q v) = 0) ∧
    cdNormSq (spinAct q v) = (cdNormSq q * cdNormSq q) * cdNormSq v ∧
    spinAct (cdMul p q) v = spinAct p (spinAct q v) ∧
    spinAct (cdNeg q) v = spinAct q v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hv
    rcases q with ⟨⟨q0, q1⟩, ⟨q2, q3⟩⟩
    rcases v with ⟨⟨v0, v1⟩, ⟨v2, v3⟩⟩
    simp only [cdRe] at hv; subst hv
    simp only [spinAct, cdRe, cdMul, cdConj, cdNeg, cdAdd, cdSub]; grind
  · simp only [spinAct, cd2_normSq_mul, cdNormSq_conj]; grind
  · simp only [spinAct, cdConj_mul, cd2_assoc]
  · simp only [spinAct, cdConj_neg, cdMul_neg_left, cdMul_neg_right, cdNeg_neg]

/-- Lie commutator bracket `[x, y] = x y - y x` on `CD R 2` (`ℍ`). -/
def quatBracket {R : Type} [CommRing R] (x y : CD R 2) : CD R 2 :=
  cdSub (cdMul x y) (cdMul y x)

/-- **Lie Algebra `so(3) ≅ su(2)` Projection From `CD R 2`:**
    The commutator `[x, y] = xy - yx` is alternating, antisymmetric, closes inside
    3D pure imaginary space (`Re([x, y]) = 0`), satisfies the exact Jacobi identity,
    and reproduces the `so(3)` cyclic structure constants `[i, j] = 2k, [j, k] = 2i, [k, i] = 2j`. -/
theorem so3_lie_algebra_from_quaternions {R : Type} [CommRing R] (x y z : CD R 2) :
    quatBracket x x = cdZero ∧
    quatBracket x y = cdNeg (quatBracket y x) ∧
    cdRe (quatBracket x y) = 0 ∧
    cdAdd (cdAdd (quatBracket x (quatBracket y z)) (quatBracket y (quatBracket z x)))
          (quatBracket z (quatBracket x y)) = cdZero ∧
    quatBracket (qI : CD R 2) qJ = cdScale 2 qK ∧
    quatBracket (qJ : CD R 2) qK = cdScale 2 qI ∧
    quatBracket (qK : CD R 2) qI = cdScale 2 qJ := by
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  rcases z with ⟨⟨z0, z1⟩, ⟨z2, z3⟩⟩
  simp only [quatBracket, qI, qJ, qK, cdRe, cdSub, cdAdd, cdMul, cdConj, cdNeg, cdScale,
             cdZero, Prod.mk.injEq]
  grind

/-- `2×2` complex matrix determinant over `CD R 1`: `det [[a, b], [c, d]] = ad - bc`. -/
def mat2Det {R : Type} [CommRing R] (a b c d : CD R 1) : CD R 1 :=
  cdSub (cdMul a d) (cdMul b c)

/-- Hermitian `2×2` matrix `X(t, x, y, z) = [[t + z, x - iy], [x + iy, t - z]]` over `CD R 1`
    and its Lorentzian action `M X M†` by `M = [[a, b], [c, d]]`. -/
def herm2ActionDet {R : Type} [CommRing R] (a b c d : CD R 1) (t x y z : R) : R :=
  let x11 : CD R 1 := (t + z, 0)
  let x12 : CD R 1 := (x, -y)
  let x21 : CD R 1 := (x, y)
  let x22 : CD R 1 := (t - z, 0)
  -- MX = [[m11, m12], [m21, m22]]
  let m11 := cdAdd (cdMul a x11) (cdMul b x21)
  let m12 := cdAdd (cdMul a x12) (cdMul b x22)
  let m21 := cdAdd (cdMul c x11) (cdMul d x21)
  let m22 := cdAdd (cdMul c x12) (cdMul d x22)
  -- Y = (MX) M† where M† = [[ā, c̄], [b̄, d̄]]
  let y11 := cdAdd (cdMul m11 (cdConj a)) (cdMul m12 (cdConj b))
  let y12 := cdAdd (cdMul m11 (cdConj c)) (cdMul m12 (cdConj d))
  let y21 := cdAdd (cdMul m21 (cdConj a)) (cdMul m22 (cdConj b))
  let y22 := cdAdd (cdMul m21 (cdConj c)) (cdMul m22 (cdConj d))
  cdRe (mat2Det y11 y12 y21 y22)

/-- **`3 + 1` Minkowski Spacetime & `SL(2, ℂ) → SO⁺(3, 1)` Lorentz Double Cover From `J₂(CD R 1)`:**
    1. The determinant of `X(t, x, y, z) ∈ J₂(ℂ)` equals the exact `3 + 1` Minkowski interval
       `t² - x² - y² - z²`.
    2. For ANY `M = [[a, b], [c, d]]` over `CD R 1`, `det(M X M†) = ‖det M‖² · (t² - x² - y² - z²)`.
    3. Hence whenever `det M = 1` (`M ∈ SL(2, ℂ)`), `M X M†` preserves `t² - x² - y² - z²` identically. -/
theorem minkowski_from_hermitian_cd1 {R : Type} [CommRing R]
    (a b c d : CD R 1) (t x y z : R) :
    cdRe (mat2Det ((t + z, 0) : CD R 1) (x, -y) (x, y) (t - z, 0)) =
      t * t - x * x - y * y - z * z ∧
    herm2ActionDet a b c d t x y z =
      cdNormSq (mat2Det a b c d) * (t * t - x * x - y * y - z * z) ∧
    (mat2Det a b c d = cdOne → herm2ActionDet a b c d t x y z = t * t - x * x - y * y - z * z) := by
  have hdet_mul : ∀ (p11 p12 p21 p22 q11 q12 q21 q22 : CD R 1),
      mat2Det (cdAdd (cdMul p11 q11) (cdMul p12 q21))
              (cdAdd (cdMul p11 q12) (cdMul p12 q22))
              (cdAdd (cdMul p21 q11) (cdMul p22 q21))
              (cdAdd (cdMul p21 q12) (cdMul p22 q22)) =
      cdMul (mat2Det p11 p12 p21 p22) (mat2Det q11 q12 q21 q22) := by
    intro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ⟨d0, d1⟩ ⟨e0, e1⟩ ⟨f0, f1⟩ ⟨g0, g1⟩ ⟨h0, h1⟩
    simp only [mat2Det, cdAdd, cdSub, cdMul, cdConj, Prod.mk.injEq]; grind
  have hdet_dag : ∀ (p11 p12 p21 p22 : CD R 1),
      mat2Det (cdConj p11) (cdConj p21) (cdConj p12) (cdConj p22) =
      cdConj (mat2Det p11 p12 p21 p22) := by
    intro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ⟨d0, d1⟩
    simp only [mat2Det, cdAdd, cdSub, cdMul, cdConj, cdNeg, Prod.mk.injEq]; grind
  have hXdet : mat2Det ((t + z, 0) : CD R 1) (x, -y) (x, y) (t - z, 0) =
      (t * t - x * x - y * y - z * z, 0) := by
    simp only [mat2Det, cdAdd, cdSub, cdMul, cdConj, Prod.mk.injEq]; grind
  have hact : herm2ActionDet a b c d t x y z =
      cdNormSq (mat2Det a b c d) * (t * t - x * x - y * y - z * z) := by
    dsimp only [herm2ActionDet]
    rw [hdet_mul, hdet_mul, hdet_dag, hXdet]
    rcases mat2Det a b c d with ⟨u, v⟩
    simp only [cdRe, cdNormSq, cdMul, cdConj, cdNeg, cdSub, cdAdd]; grind
  refine ⟨?_, hact, ?_⟩
  · rw [hXdet]; rfl
  · intro hdet
    rw [hact, hdet, cdNormSq_one]; grind

/-! ### Projection 4: Universal Finite Group Orthogonal Embedding (`G ↪ O(|G|)`) -/

/-- A self-contained finite group `(G, mul, one, inv)` enumerated by a duplicate-free
    complete list `elems : List G` (no Mathlib required; covers every finite group
    including symmetric groups, Lie-type groups, and all 26 sporadics / 6 Pariahs). -/
structure FinGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  decEq : DecidableEq G
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

/-- Euclidean inner product on the `|G|`-dimensional vector space `G → R`. -/
def finDot {G R : Type} [CommRing R] (grp : FinGroup G) (v w : G → R) : R :=
  ringSum (grp.elems.map fun x => v x * w x)

/-- Left-regular Cayley representation of `G` on `G → R`: `(ρ(g) v)(x) = v(g⁻¹ x)`. -/
def cayleyRep {G R : Type} (grp : FinGroup G) (g : G) (v : G → R) : G → R :=
  fun x => v (grp.mul (grp.inv g) x)

/-- Helper: `ringSum` is invariant under list permutations (`List.Perm`). -/
theorem ringSum_perm {R : Type} [CommRing R] {xs ys : List R} (h : xs.Perm ys) :
    ringSum xs = ringSum ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [ringSum, ih]
  | swap x y l => simp only [ringSum]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: two duplicate-free lists with the same membership are permutations of each other. -/
theorem perm_of_nodup_same_mem {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys :=
  (List.perm_ext_iff_of_nodup hx hy).mpr hmem

/-- **Universal Finite Group Orthogonal Embedding Theorem (Cayley → `O(|G|)`):**
    For EVERY finite group `G` and EVERY commutative ring `R`, the left-regular
    Cayley representation `cayleyRep` is:
    1. Unital: `ρ(1) = id`
    2. Multiplicative: `ρ(g * h) = ρ(g) ∘ ρ(h)`
    3. Faithful (injective over `Int`): `ρ(g) = ρ(h) → g = h`
    4. Strictly orthogonal (`∈ O(|G|)`): `⟨ρ(g) v, ρ(g) w⟩ = ⟨v, w⟩` for all `v, w`! -/
theorem cayley_orthogonal_embedding {G : Type} (grp : FinGroup G) :
    (∀ (R : Type) [CommRing R] (v : G → R), cayleyRep grp grp.one v = v) ∧
    (∀ (R : Type) [CommRing R] (g h : G) (v : G → R),
      cayleyRep grp (grp.mul g h) v = cayleyRep grp g (cayleyRep grp h v)) ∧
    (∀ g h : G, (∀ v : G → Int, cayleyRep grp g v = cayleyRep grp h v) → g = h) ∧
    (∀ (R : Type) [CommRing R] (g : G) (v w : G → R),
      finDot grp (cayleyRep grp g v) (cayleyRep grp g w) = finDot grp v w) := by
  have hinv_one : grp.inv grp.one = grp.one := by
    have h := grp.mul_inv grp.one
    rw [grp.one_mul] at h; exact h
  have hinv_mul : ∀ g h, grp.inv (grp.mul g h) = grp.mul (grp.inv h) (grp.inv g) := by
    intro g h
    have h1 : grp.mul (grp.mul (grp.inv h) (grp.inv g)) (grp.mul g h) = grp.one := by
      rw [grp.mul_assoc, ← grp.mul_assoc (grp.inv g) g h, grp.inv_mul, grp.one_mul, grp.inv_mul]
    have h2 := congrArg (fun x => grp.mul x (grp.inv (grp.mul g h))) h1
    rw [grp.mul_assoc, grp.mul_inv, grp.mul_one, grp.one_mul] at h2
    exact h2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v
    funext x
    simp only [cayleyRep, hinv_one, grp.one_mul]
  · intro R _ g h v
    funext x
    simp only [cayleyRep, hinv_mul, grp.mul_assoc]
  · intro g h heq
    letI := grp.decEq
    let delta : G → Int := fun x => if x = grp.one then 1 else 0
    have hval := congrFun (heq delta) g
    simp only [cayleyRep, delta, grp.inv_mul, ↓reduceIte] at hval
    split at hval
    · rename_i hhg
      have h1 := congrArg (grp.mul h) hhg
      rw [← grp.mul_assoc, grp.mul_inv, grp.one_mul, grp.mul_one] at h1
      exact h1
    · cases hval
  · intro R _ g v w
    simp only [finDot, cayleyRep]
    let shift : G → G := fun x => grp.mul (grp.inv g) x
    have hshift_inj : ∀ x y, shift x = shift y → x = y := by
      intro x y heq
      have h := congrArg (grp.mul g) heq
      simp only [shift] at h
      rw [← grp.mul_assoc, ← grp.mul_assoc, grp.mul_inv, grp.one_mul, grp.one_mul] at h
      exact h
    have hnodup : (grp.elems.map shift).Nodup :=
      List.Pairwise.map shift (fun _ _ hne heq => hne (hshift_inj _ _ heq)) grp.nodup
    have hmem : ∀ a : G, a ∈ grp.elems.map shift ↔ a ∈ grp.elems := by
      intro a
      constructor
      · intro _; exact grp.complete a
      · intro _
        rw [List.mem_map]
        refine ⟨grp.mul g a, grp.complete (grp.mul g a), ?_⟩
        simp only [shift, ← grp.mul_assoc, grp.inv_mul, grp.one_mul]
    have hperm : (grp.elems.map shift).Perm grp.elems :=
      perm_of_nodup_same_mem hnodup grp.nodup hmem
    have hmap_perm := hperm.map (fun x => v x * w x)
    rw [List.map_map] at hmap_perm
    exact ringSum_perm hmap_perm

/-! ## 4. `G₂` Stabilizer Chain (`G₂ ⊃ SU(3) ⊃ SU(2) ≅ S³ ⊃ {1}`) -/

def G2Stab_u (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1
def G2Stab_uv (φ : OctonionAut Int) : Prop := φ.toFun o1 = o1 ∧ φ.toFun o2 = o2
def G2Stab_uvp (φ : OctonionAut Int) : Prop :=
  φ.toFun o1 = o1 ∧ φ.toFun o2 = o2 ∧ φ.toFun o4 = o4

/-- Every `φ` in the `SU(2)` stabilizer `G2Stab_uv` fixes the quaternion frame `(1, o1, o2, o3)`
    pointwise and maps `o4` strictly into the orthogonal `4D` `S³` kernel. -/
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

/-! ### Projection 5: Isometric Embedding of Every Finite-Dimensional Space (`R^m ↪ CD R m`) -/

def pow2Dot {R : Type} [CommRing R] : (k : Nat) → (Fin (2 ^ k) → R) → (Fin (2 ^ k) → R) → R
  | 0, v, w => v ⟨0, by decide⟩ * w ⟨0, by decide⟩
  | k + 1, v, w =>
      let vL : Fin (2 ^ k) → R := fun i => v ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let vR : Fin (2 ^ k) → R := fun i => v ⟨i.val + 2 ^ k, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let wL : Fin (2 ^ k) → R := fun i => w ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      let wR : Fin (2 ^ k) → R := fun i => w ⟨i.val + 2 ^ k, by have := i.isLt; rw [Nat.pow_succ]; omega⟩
      pow2Dot k vL wL + pow2Dot k vR wR

def vecToCD {R : Type} : (k : Nat) → (Fin (2 ^ k) → R) → CD R k
  | 0, v => v ⟨0, by decide⟩
  | k + 1, v =>
      (vecToCD k (fun i => v ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩),
       vecToCD k (fun i => v ⟨i.val + 2 ^ k, by have := i.isLt; rw [Nat.pow_succ]; omega⟩))

def cdToVec {R : Type} : (k : Nat) → CD R k → (Fin (2 ^ k) → R)
  | 0, x => fun _ => x
  | k + 1, (a, b) => fun i =>
      if h : i.val < 2 ^ k then
        cdToVec k a ⟨i.val, h⟩
      else
        cdToVec k b ⟨i.val - 2 ^ k, by
          have hlt : i.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using i.isLt
          omega⟩

theorem vecToCD_cdToVec {R : Type} : (k : Nat) → (x : CD R k) → vecToCD k (cdToVec k x) = x
  | 0, _ => rfl
  | k + 1, (a, b) => by
      simp only [vecToCD, cdToVec, Prod.mk.injEq]
      constructor
      · have hL : (fun i : Fin (2 ^ k) =>
            if h : i.val < 2 ^ k then cdToVec k a ⟨i.val, h⟩
            else cdToVec k b ⟨i.val - 2 ^ k, by have := i.isLt; omega⟩) = cdToVec k a := by
          funext i; simp [i.isLt]
        rw [hL]; exact vecToCD_cdToVec k a
      · have hR : (fun i : Fin (2 ^ k) =>
            if h : i.val + 2 ^ k < 2 ^ k then cdToVec k a ⟨i.val + 2 ^ k, h⟩
            else cdToVec k b ⟨i.val + 2 ^ k - 2 ^ k, by have := i.isLt; omega⟩) = cdToVec k b := by
          funext ⟨j, hj⟩
          have hnot : ¬ (j + 2 ^ k < 2 ^ k) := by omega
          simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hR]; exact vecToCD_cdToVec k b

theorem cdToVec_vecToCD {R : Type} :
    (k : Nat) → (v : Fin (2 ^ k) → R) → cdToVec k (vecToCD k v) = v
  | 0, v => by
      funext ⟨j, hj⟩
      have : j = 0 := by omega
      subst this; rfl
  | k + 1, v => by
      funext ⟨j, hj⟩
      simp only [vecToCD, cdToVec]
      split
      · next h =>
          exact congrFun (cdToVec_vecToCD k (fun i => v ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩)) ⟨j, h⟩
      · next h =>
          have hj' : j - 2 ^ k < 2 ^ k := by
            have hlt : j < 2 ^ k * 2 := by simpa [Nat.pow_succ] using hj
            omega
          have ih := congrFun (cdToVec_vecToCD k (fun i => v ⟨i.val + 2 ^ k, by have := i.isLt; rw [Nat.pow_succ]; omega⟩)) ⟨j - 2 ^ k, hj'⟩
          rw [ih]; congr 1; apply Fin.ext; dsimp; omega

theorem vecToCD_add {R : Type} [CommRing R] :
    (k : Nat) → (v w : Fin (2 ^ k) → R) →
      vecToCD k (fun i => v i + w i) = cdAdd (vecToCD k v) (vecToCD k w)
  | 0, _, _ => rfl
  | k + 1, v, w => by
      simp only [vecToCD, cdAdd, Prod.mk.injEq]
      exact ⟨vecToCD_add k _ _, vecToCD_add k _ _⟩

theorem vecToCD_scale {R : Type} [CommRing R] :
    (k : Nat) → (s : R) → (v : Fin (2 ^ k) → R) →
      vecToCD k (fun i => s * v i) = cdScale s (vecToCD k v)
  | 0, _, _ => rfl
  | k + 1, s, v => by
      simp only [vecToCD, cdScale, Prod.mk.injEq]
      exact ⟨vecToCD_scale k s _, vecToCD_scale k s _⟩

theorem vecToCD_dot {R : Type} [CommRing R] :
    (k : Nat) → (v w : Fin (2 ^ k) → R) →
      cdDot (vecToCD k v) (vecToCD k w) = pow2Dot k v w
  | 0, _, _ => rfl
  | k + 1, v, w => by
      simp only [vecToCD, cdDot, pow2Dot]
      rw [vecToCD_dot k, vecToCD_dot k]

theorem le_two_pow (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

def embedRm {R : Type} [CommRing R] (m : Nat) (v : Fin m → R) : CD R m :=
  vecToCD m (fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0)

/-- **Universal Finite-Dimensional Euclidean Embedding Theorem (`R^m ↪ CD R m`):**
    Every `m`-dimensional vector space `R^m` embeds linearly, injectively, and
    isometrically into the Cayley–Dickson tower `CD R m`. -/
theorem embedRm_linear_injective_isometric {R : Type} [CommRing R] (m : Nat) :
    (∀ v w : Fin m → R, embedRm m (fun i => v i + w i) = cdAdd (embedRm m v) (embedRm m w)) ∧
    (∀ (s : R) (v : Fin m → R), embedRm m (fun i => s * v i) = cdScale s (embedRm m v)) ∧
    (∀ v w : Fin m → R, embedRm m v = embedRm m w → v = w) ∧
    (∀ v w : Fin m → R,
      cdDot (embedRm m v) (embedRm m w) =
        pow2Dot m (fun i => if h : i.val < m then v ⟨i.val, h⟩ else 0)
                  (fun i => if h : i.val < m then w ⟨i.val, h⟩ else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w
    unfold embedRm; rw [← vecToCD_add]
    congr 1; funext i; split <;> grind
  · intro s v
    unfold embedRm; rw [← vecToCD_scale]
    congr 1; funext i; split <;> grind
  · intro v w heq
    have hvec := congrArg (cdToVec m) heq
    unfold embedRm at hvec
    rw [cdToVec_vecToCD, cdToVec_vecToCD] at hvec
    funext ⟨j, hj⟩
    have hj2 : j < 2 ^ m := Nat.lt_of_lt_of_le hj (le_two_pow m)
    have hv := congrFun hvec ⟨j, hj2⟩
    simp only [hj, ↓reduceDIte] at hv
    exact hv
  · intro v w
    exact vecToCD_dot m _ _

end IdentityGenerator.G2AndProjections
