# Important Theorems & Research Directions

This folder collects the technical results, numerical verifications, and open research extensions that sit **around** the minimal 278-theorem Lean 4 core in [../IdentityGenerator/](../IdentityGenerator/). Keeping them here preserves the core repository and README as a tight, minimal argument while ensuring no proven insight, calculation, or future direction is lost.

## Contents

1. **[01 · Perpendicularity, Linearization & Counting](01_perpendicularity_linearization_and_counting.md)**
   Why perpendicularity (`1 ⊥ i`) is definitional to linearization (`T_r S^n = r^⊥`) and why algebra and geometry are inseparable, why `2 ↔ 1/2` is fundamental, irrationality as a non-closing relational return, the physical/measurement derivations of the `90°` quarter-turn, parallel-transport invariance (`P J_p = J_q P`), and the **triadic axis recurrence** (`(2^n - 1) + 1 + (2^n - 1) = 2^{n+1} - 1`: `1+1+1 = 3 → 3+1+3 = 7 → 7+1+7 = 15`).
2. **[02 · Folding Space Without Loss, Holography & Cayley–Dickson Recovery](02_folding_space_holography_and_cd_recovery.md)**
   Unbounded `2^n` Platonic state space vs. finite observability ceilings (`1+1 → 2+2 → 4+4 → 8+8`), exact Parseval tight-frame folding of `2^{k+3}` Euclidean space (spatially as an erasure-resilient holographic code and temporally through Hadamard cycling), **uniqueness of Cayley–Dickson doubling** (`hurwitz_albert_doubling_unique`, universal `S¹` closure `cd_mul_conj_self`, why Clifford `Cl(0, n)` & matrix algebras fail closure while `Cl(0, 7)` projects directly from `CD_3`), the **First-Block Universal Decoder** (`mod 5` separation), arithmetic tensor geometry (`16 = 8 ⊕ 4 ⊕ 4`), aligned quaternion edit traces (`T = 0, ±D`), **representation theory across robotics, Transformers & LLM geometry** (`RoPE`, `GeoPE`, `LRH`, `PRH` / *"Plato's Key"*, `OctE`, multi-head tight frames), and the **Problem-Solving Preservation Map** (invariant → forced minimal geometry/algebra).
3. **[03 · Zeta, Primes & Physical/Chemical Phase Transitions](03_zeta_primes_and_phase_transitions.md)**
   How `1/2`-balance phase cancellation links `S¹⁵`, `ζ(s)` (`48.79%` mean-square prime-error improvement), and statistical mechanics: exact `S¹⁵` zero-divisor condensation at `β_c = 2` (`Z(β) = 42 B(6, 2 - β)`, `g_{ββ} ~ (2 - β)^{-2}`), Lee–Yang zeros on `S¹`, exact `90°` Fisher-orthogonal observables (`E ⊥ M`) locking joint distinguishability volume `√(det g)` dead-on onto `T / T_c = 1.00`, and an open physics note linking **confinement (`SU(3)`), electromagnetism (`U(1)`), and gravity (spin-2 double copy / horizon curvature)** on the relational grid.
   - Reproducible script: [scripts/phase_transition_probe.py](scripts/phase_transition_probe.py)
4. **[04 · Active Observers, Geometric Prediction Error & System Psychology](04_active_observers_psychology_and_reproduction.md)**
   Geometric Prediction Error (`σ_t = d(C_t, 𝕀)`, closure harmony vs. Kuramoto unison, criticality as necessity), embodied confounding (`(d_+ ± d_-)/2`), the useful observer scale window (`g_eff² > 2Kε`), architectural orthogonality (`readSample(U(s, m)) = s`), avoidance blindness & hidden control (`d = e - u`), reproducible lineages (`C_∞`), and hereditary collective blindness (`E_{t+1} = f_t ∘ E_t`).

## Status Map

| Result | Status | Best Publication / Next Target |
|---|---|---|
| Universal `2^k` recovery + `1/2`-balance orthogonality + 32D non-orthogonal witness | Machine-checked in Lean 4 (`HopfAndSedenions.lean`) | Standalone algebra paper (with First-Block Decoder) |
| First-Block Universal Decoder (`∑ mkObserver(s, A) X = 2^k ι_k(a₀) X`) & `mod 5` rank separation | Paper proof + exact Smith-factor check | Add to `HopfAndSedenions.lean` (optional) + algebra paper |
| `16 = 8 ⊕ 4 ⊕ 4` holographic resilience (`W = (r + s/2) log₂ p = 20 log₂ p`) | Exact rank & tensor-value calculation | Algebra / information-geometry paper |
| `S¹⁵` log-det condensation (`β_c = 2`, `g_{ββ} ~ (2 - β)^{-2}`) & `E ⊥ M` `√(det g)` peak at `T_c` | Exact closed form + `65,536`-state verification (`phase_transition_probe.py`) | Extend to 2D XY (BKT) & Potts (1st vs 2nd order) |
| Explicit RH mean-square bound (`I(X)/X² < 0.4405668`, `-48.79%`) | Verified preprint (`improved-mean-square-bound`) | Unconditional explicit bound post-Alpöge (Nov 2026) |
| Aligned quaternion edit trace (`T = 0, ±D`) & loop commutator (`‖IB - BI‖² = 4‖h‖²`) | Exact derivation | Bridge to `Geometrical Theory of Communication` (`F20`) |
| Active observer, scale window, avoidance (`d = e - u`), `C_∞`, hereditary blindness | Formalized derivations | System Psychology thesis & Open Research Network |
| Side physics exploration (`G_-(A) ≡ G_+(A)`, `d_crit = 4`) | Machine-checked separately in `qg-test-suite` (`F9`) | Kept strictly separate from `identity-generator` |
