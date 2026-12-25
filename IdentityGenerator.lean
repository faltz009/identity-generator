import IdentityGenerator.RelationalLaws
import IdentityGenerator.QuarterTurn
import IdentityGenerator.CayleyDickson
import IdentityGenerator.HopfAndSedenions
import IdentityGenerator.G2AndProjections

/-!
# Identity Generator — Minimal 5-Layer Pure Lean 4 Core Formalization

Zero Mathlib. Zero external dependencies. Zero `sorry`. Zero custom axioms.

Every layer asks **one single question**:
  *"What is the minimum needed to recover identity — to extract the information
    relevant to this layer of the interaction net?"*

An "observer" here is not a mystical agent outside reality (`observer_inside_world`),
but the **silently implied orthogonal reference / compatible measurement setup**
held fixed whenever any thing is named or measured.

1. `IdentityGenerator.RelationalLaws` (**17 theorems, zero axioms**):
   Law 1 (Existence is Interaction: one connected web, observer inside reality) &
   Law 2 (Coherence Requires Directionality: directed loops resolve static Liar
   and Lawvere diagonal walls; memory requires state; order requires breaking
   commutativity).
2. `IdentityGenerator.QuarterTurn` (**38 theorems, imports `RelationalLaws`**):
   Minimum to recover ONE distinction: unique minimum admissible order `k = 4`
   (`1`, `S⁰`, `C₃` fail; distinction + non-collapsing step + exact opposition
   ↔ `4 ≤ k ∧ 2 ∣ k`), exact orthonormal measurement frame `x = ⟨e,x⟩e + ⟨Je,x⟩Je`
   & Parseval conservation, forced complex multiplication, loop arithmetic tied
   to Law 2 (`quarterTurn_eq_iterateRef`), and executable compilers (`compileBool`,
   `compileMulti`, `compileTuringStep`) for every Boolean function and Turing step.
3. `IdentityGenerator.CayleyDickson` (**96 theorems, imports `QuarterTurn`**):
   Minimum to recover interaction ORDER (`4D`, `S³`) and CONTEXT/GROUPING (`8D`, `S⁷`)
   without losing lengths: exact bridge `cd1_eq_quarterTurn`, 3-line doubling rule
   `CD`, universal `cdConj_mul` & `cd_parallelogram`, sharp Hurwitz dichotomies
   (`↔ n ≤ 3`, single-reference ceiling), Moufang identities at `8D`, and
   qualitative closure at `16D`.
4. `IdentityGenerator.HopfAndSedenions` (**67 theorems, imports `CayleyDickson`**):
   Minimum to recover identity when ONE reference hits a blind spot (`16D`, `S¹⁵`)
   and across arbitrary composite nets (`2^{k+3}`): unified Hopf maps, universal
   `2^k`-reference conservation & exact decoding (`decode_readings_exact`,
   `readings_determine_int_state`), 32D non-orthogonal recovery witness, the exact
   `1/2`-balance iff orthogonality theorem (`observers_orthogonal_iff_balanced`),
   `16 = 8 + 4 + 4` anti-associative kernel (for purely imaginary perpendicular
   `1/2`-balanced zero divisors), observer–object complementarity duality
   (`A'·X' = (A·X)'`), and quadratic `2 ↔ 1/2` orthogonality.
5. `IdentityGenerator.G2AndProjections` (**47 theorems, imports `HopfAndSedenions`**):
   Upper closure (`G₂ = Aut(𝕆) ↔` `16D` zero-divisor pairs, stabilizer chain
   `G₂ ⊃ SU(3) ⊃ SU(2) ≅ S³ ⊃ {1}`) and concrete projections from the same tower:
   bits `S⁰`, scalar arithmetic `R ↪ CD R n`, Clifford `Cl(0, 2)` & `Spin(3) → SO(3)`,
   isometric Euclidean embedding `R^m ↪ CD R m`, and universal finite group
   orthogonal embedding `G ↪ O(|G|)`.
-/
