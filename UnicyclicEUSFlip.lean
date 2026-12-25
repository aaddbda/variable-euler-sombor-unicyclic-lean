/-
Copyright (c) 2026 Wangchaohong Ke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wangchaohong Ke
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Variable Euler–Sombor Phase Transitions on Chemical Unicyclic Graphs

This module provides a complete, unconditional, floating-point-free Lean 4.36.0 proof
of three infinite families of chemical unicyclic graphs (`Δ ≤ 4`, `#E = |V|`, exact girth
`g ∈ {3, 4}`) exhibiting strict maximizer phase transitions for the variable Euler–Sombor
index `EUS_lam(G) = ∑_{uv ∈ E(G)} √(d_u² + d_v² + lam * d_u * d_v)` on `lam ∈ (-2, 2)`:

1. **Family #1 (`g = 4`, `n = 12 + 3*m`)**: exact critical phase transition at
   `lambdaCritG4 := (-85 + 8 * Real.sqrt 22) / 28 ∈ (-169560/100000, -169559/100000)`
   with edge-type delta `{'m14': -2, 'm24': 6, 'm44': -4}`.
2. **Family #2 (`g = 3`, `n = 11 + 3*m`)**: exact critical phase transition at
   `lambdaCritG3 := (-66 + 6 * Real.sqrt 29) / 23 ∈ (-146474/100000, -146473/100000)`
   with edge-type delta `{'m14': -1, 'm24': 4, 'm34': -3}`.
3. **Family #3 (`g = 4`, `n = 11 + 3*m`)**: sharp flip bracket strictly above `-1.0004`
   (`Delta(-10004/10000) > 0 > Delta(-10003/10000)`) with edge-type delta
   `{'m13': -1, 'm24': 4, 'm34': -2, 'm44': -1}`, penetrating nearly to `lam = -1`,
   while remaining strictly negative on `[-1, 2)` (and hence on `[0, 2)`).
4. **Positive half-line stability (`lam ∈ [0, 2)`)**: all three phase-transition swaps
   are strictly negative on `[0, 2)`, matching the classical Euler–Sombor (`lam = 1`)
   and Sombor (`lam = 0`) regime.
-/

@[expose] public section

namespace UnicyclicEUSFlip

open SimpleGraph Finset Real

/-- Variable Euler–Sombor weight of an edge with endpoint degrees `a, b`. -/
noncomputable def eusEdgeWeight (lam : ℝ) (a b : ℕ) : ℝ :=
  Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + lam * (a : ℝ) * (b : ℝ))

lemma eusEdgeWeight_comm (lam : ℝ) (a b : ℕ) :
    eusEdgeWeight lam a b = eusEdgeWeight lam b a := by
  unfold eusEdgeWeight
  exact congrArg Real.sqrt (by ring)

/-- Graph-theoretic variable Euler–Sombor index summed over `G.edgeFinset`. -/
noncomputable def varEUSIndex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (lam : ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => eusEdgeWeight lam (G.degree u) (G.degree v),
    fun u v => by dsimp only; exact eusEdgeWeight_comm lam _ _⟩ e

/-- A graph is triangle-free if no three mutually adjacent vertices exist. -/
def TriangleFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬G.Adj a c

/-- Chemical unicyclic graph with exact edge count `n`, `Δ ≤ 4`, and connectedness. -/
def IsChemUnicyclic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ (∀ v : Fin n, G.degree v ≤ 4) ∧ G.edgeFinset.card = n

/-- Exact critical threshold for Family #1 (`g = 4`, `n = 12 + 3*m`). -/
noncomputable def lambdaCritG4 : ℝ := (-85 + 8 * Real.sqrt 22) / 28

/-- Exact critical threshold for Family #2 (`g = 3`, `n = 11 + 3*m`). -/
noncomputable def lambdaCritG3 : ℝ := (-66 + 6 * Real.sqrt 29) / 23

/-- Second (spurious, `< -2`) root of Family #1's quadratic. -/
private noncomputable def lambdaCritG4' : ℝ := (-85 - 8 * Real.sqrt 22) / 28

/-- Second (spurious, `< -2`) root of Family #2's quadratic. -/
private noncomputable def lambdaCritG3' : ℝ := (-66 - 6 * Real.sqrt 29) / 23

/-- Exact bracket `-169560/100000 < lambdaCritG4 < -169559/100000`. -/
theorem lambdaCritG4_bounds :
    (-169560 : ℝ) / 100000 < lambdaCritG4 ∧ lambdaCritG4 < (-169559 : ℝ) / 100000 := by
  unfold lambdaCritG4
  have hsq : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 22 := Real.sqrt_nonneg 22
  have hlo : (4690415 : ℝ) / 1000000 < Real.sqrt 22 := by nlinarith
  have hhi : Real.sqrt 22 < (4690416 : ℝ) / 1000000 := by nlinarith
  constructor <;> linarith

/-- Exact bracket `-146474/100000 < lambdaCritG3 < -146473/100000`. -/
theorem lambdaCritG3_bounds :
    (-146474 : ℝ) / 100000 < lambdaCritG3 ∧ lambdaCritG3 < (-146473 : ℝ) / 100000 := by
  unfold lambdaCritG3
  have hsq : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg 29
  have hlo : (5385164 : ℝ) / 1000000 < Real.sqrt 29 := by nlinarith
  have hhi : Real.sqrt 29 < (5385165 : ℝ) / 1000000 := by nlinarith
  constructor <;> linarith

/-- Closed-form edge-type swap difference for Family #1 (`{'m14': -2, 'm24': 6, 'm44': -4}`). -/
noncomputable def deltaG4 (lam : ℝ) : ℝ :=
  6 * eusEdgeWeight lam 2 4 - 2 * eusEdgeWeight lam 1 4 - 4 * eusEdgeWeight lam 4 4

/-- Closed-form edge-type swap difference for Family #2 (`{'m14': -1, 'm24': 4, 'm34': -3}`). -/
noncomputable def deltaG3 (lam : ℝ) : ℝ :=
  4 * eusEdgeWeight lam 2 4 - eusEdgeWeight lam 1 4 - 3 * eusEdgeWeight lam 3 4

/-- Closed-form edge-type swap difference for Family #3
    (`{'m13': -1, 'm24': 4, 'm34': -2, 'm44': -1}`). -/
noncomputable def deltaG4n11 (lam : ℝ) : ℝ :=
  4 * eusEdgeWeight lam 2 4 - eusEdgeWeight lam 1 3 - 2 * eusEdgeWeight lam 3 4 -
    eusEdgeWeight lam 4 4

/-! ### Exact Algebraic Phase Transition Theorems -/

private lemma eus_rad_pos {lam : ℝ} (hlam : -2 < lam) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 + lam * (a : ℝ) * (b : ℝ) := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ)), mul_pos ha' hb']

private lemma deltaG4_sign_iff {lam : ℝ} (hlam : -2 < lam) :
    (0 < deltaG4 lam ↔ lam < lambdaCritG4) ∧
    (deltaG4 lam = 0 ↔ lam = lambdaCritG4) ∧
    (deltaG4 lam < 0 ↔ lambdaCritG4 < lam) := by
  have hp24 : 0 < (20 : ℝ) + 8 * lam := by linarith
  have hp14 : 0 < (17 : ℝ) + 4 * lam := by linarith
  have hp44 : 0 < (32 : ℝ) + 16 * lam := by linarith
  have hr24 : eusEdgeWeight lam 2 4 = Real.sqrt (20 + 8 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have hr14 : eusEdgeWeight lam 1 4 = Real.sqrt (17 + 4 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have hr44 : eusEdgeWeight lam 4 4 = Real.sqrt (32 + 16 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have h1 : 0 < 3 * Real.sqrt (20 + 8 * lam) := by positivity
  have h2 : 0 < Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam) := by positivity
  have hlin : 0 < 35 + 4 * lam := by linarith
  have hprod : 0 ≤ (17 + 4 * lam) * (32 + 16 * lam) := by positivity
  have hpoly : (35 + 4 * lam) ^ 2 - 16 * ((17 + 4 * lam) * (32 + 16 * lam)) =
      -1008 * (lam - lambdaCritG4) * (lam - lambdaCritG4') := by
    unfold lambdaCritG4 lambdaCritG4'
    have hsq : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; ring
  have hneg2 : 0 < lam - lambdaCritG4' := by
    unfold lambdaCritG4'
    have hsq : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 22 := Real.sqrt_nonneg 22
    have hlo : (4 : ℝ) < Real.sqrt 22 := by nlinarith
    linarith
  have hd : deltaG4 lam = 2 * (3 * Real.sqrt (20 + 8 * lam) -
      (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam))) := by
    unfold deltaG4; rw [hr24, hr14, hr44]; ring
  have hsq_eq : (3 * Real.sqrt (20 + 8 * lam)) ^ 2 -
      (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 =
      (35 + 4 * lam) - 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by
    rw [mul_pow, add_sq, mul_pow,
      Real.sq_sqrt hp24.le, Real.sq_sqrt hp14.le, Real.sq_sqrt hp44.le,
      Real.sqrt_mul hp14.le]
    ring
  have hpos_iff : 0 < deltaG4 lam ↔ lam < lambdaCritG4 := by
    rw [hd]
    constructor
    · intro h
      have hs : (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 <
          (3 * Real.sqrt (20 + 8 * lam)) ^ 2 := by nlinarith
      have hmid : 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) < 35 + 4 * lam := by linarith
      have hnn : 0 ≤ 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by positivity
      have hs2 : (4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam))) ^ 2 <
          (35 + 4 * lam) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hprod] at hs2
      nlinarith
    · intro h
      have hs2 : (4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam))) ^ 2 <
          (35 + 4 * lam) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod]; nlinarith
      have hmid : 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) < 35 + 4 * lam := by
        have hnn : 0 ≤ 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by positivity
        nlinarith
      have hs : (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 <
          (3 * Real.sqrt (20 + 8 * lam)) ^ 2 := by linarith
      nlinarith
  have hneg_iff : deltaG4 lam < 0 ↔ lambdaCritG4 < lam := by
    rw [hd]
    constructor
    · intro h
      have hs : (3 * Real.sqrt (20 + 8 * lam)) ^ 2 <
          (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 := by nlinarith
      have hmid : 35 + 4 * lam < 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by linarith
      have hs2 : (35 + 4 * lam) ^ 2 <
          (4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam))) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hprod] at hs2
      nlinarith
    · intro h
      have hs2 : (35 + 4 * lam) ^ 2 <
          (4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod]; nlinarith
      have hmid : 35 + 4 * lam < 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by
        have hnn : 0 ≤ 4 * Real.sqrt ((17 + 4 * lam) * (32 + 16 * lam)) := by positivity
        nlinarith
      have hs : (3 * Real.sqrt (20 + 8 * lam)) ^ 2 <
          (Real.sqrt (17 + 4 * lam) + 2 * Real.sqrt (32 + 16 * lam)) ^ 2 := by linarith
      nlinarith
  have hzero_iff : deltaG4 lam = 0 ↔ lam = lambdaCritG4 := by
    constructor
    · intro h
      rcases lt_trichotomy lam lambdaCritG4 with hlt | heq | hgt
      · linarith [hpos_iff.mpr hlt]
      · exact heq
      · linarith [hneg_iff.mpr hgt]
    · intro h
      rcases lt_trichotomy (deltaG4 lam) 0 with hlt | heq | hgt
      · linarith [hneg_iff.mp hlt]
      · exact heq
      · linarith [hpos_iff.mp hgt]
  exact ⟨hpos_iff, hzero_iff, hneg_iff⟩

private lemma deltaG3_sign_iff {lam : ℝ} (hlam : -2 < lam) :
    (0 < deltaG3 lam ↔ lam < lambdaCritG3) ∧
    (deltaG3 lam = 0 ↔ lam = lambdaCritG3) ∧
    (deltaG3 lam < 0 ↔ lambdaCritG3 < lam) := by
  have hp24 : 0 < (20 : ℝ) + 8 * lam := by linarith
  have hp14 : 0 < (17 : ℝ) + 4 * lam := by linarith
  have hp34 : 0 < (25 : ℝ) + 12 * lam := by linarith
  have hr24 : eusEdgeWeight lam 2 4 = Real.sqrt (20 + 8 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have hr14 : eusEdgeWeight lam 1 4 = Real.sqrt (17 + 4 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have hr34 : eusEdgeWeight lam 3 4 = Real.sqrt (25 + 12 * lam) := by
    unfold eusEdgeWeight; congr 1; push_cast; ring
  have h1 : 0 < 4 * Real.sqrt (20 + 8 * lam) := by positivity
  have h2 : 0 < Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam) := by positivity
  have hlin : 0 < 39 + 8 * lam := by linarith
  have hprod : 0 ≤ (17 + 4 * lam) * (25 + 12 * lam) := by positivity
  have hpoly : (39 + 8 * lam) ^ 2 - 9 * ((17 + 4 * lam) * (25 + 12 * lam)) =
      -368 * (lam - lambdaCritG3) * (lam - lambdaCritG3') := by
    unfold lambdaCritG3 lambdaCritG3'
    have hsq : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq]; ring
  have hneg2 : 0 < lam - lambdaCritG3' := by
    unfold lambdaCritG3'
    have hsq : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 29 := Real.sqrt_nonneg 29
    have hlo : (5 : ℝ) < Real.sqrt 29 := by nlinarith
    linarith
  have hd : deltaG3 lam = 4 * Real.sqrt (20 + 8 * lam) -
      (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) := by
    unfold deltaG3; rw [hr24, hr14, hr34]; ring
  have hsq_eq : (4 * Real.sqrt (20 + 8 * lam)) ^ 2 -
      (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) ^ 2 =
      2 * ((39 + 8 * lam) - 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam))) := by
    rw [mul_pow, add_sq, mul_pow,
      Real.sq_sqrt hp24.le, Real.sq_sqrt hp14.le, Real.sq_sqrt hp34.le,
      Real.sqrt_mul hp14.le]
    ring
  have hpos_iff : 0 < deltaG3 lam ↔ lam < lambdaCritG3 := by
    rw [hd]
    constructor
    · intro h
      have hs : (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) ^ 2 <
          (4 * Real.sqrt (20 + 8 * lam)) ^ 2 := by nlinarith
      have hmid : 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) < 39 + 8 * lam := by linarith
      have hnn : 0 ≤ 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) := by positivity
      have hs2 : (3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam))) ^ 2 <
          (39 + 8 * lam) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hprod] at hs2
      nlinarith
    · intro h
      have hs2 : (3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam))) ^ 2 <
          (39 + 8 * lam) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod]; nlinarith
      have hmid : 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) < 39 + 8 * lam := by
        have hnn : 0 ≤ 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) := by positivity
        nlinarith
      have hs : (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) ^ 2 <
          (4 * Real.sqrt (20 + 8 * lam)) ^ 2 := by linarith
      nlinarith
  have hneg_iff : deltaG3 lam < 0 ↔ lambdaCritG3 < lam := by
    rw [hd]
    constructor
    · intro h
      have hs : (4 * Real.sqrt (20 + 8 * lam)) ^ 2 <
          (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) ^ 2 := by nlinarith
      have hmid : 39 + 8 * lam < 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) := by linarith
      have hs2 : (39 + 8 * lam) ^ 2 <
          (3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam))) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt hprod] at hs2
      nlinarith
    · intro h
      have hs2 : (39 + 8 * lam) ^ 2 <
          (3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hprod]; nlinarith
      have hmid : 39 + 8 * lam < 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) := by
        have hnn : 0 ≤ 3 * Real.sqrt ((17 + 4 * lam) * (25 + 12 * lam)) := by positivity
        nlinarith
      have hs : (4 * Real.sqrt (20 + 8 * lam)) ^ 2 <
          (Real.sqrt (17 + 4 * lam) + 3 * Real.sqrt (25 + 12 * lam)) ^ 2 := by linarith
      nlinarith
  have hzero_iff : deltaG3 lam = 0 ↔ lam = lambdaCritG3 := by
    constructor
    · intro h
      rcases lt_trichotomy lam lambdaCritG3 with hlt | heq | hgt
      · linarith [hpos_iff.mpr hlt]
      · exact heq
      · linarith [hneg_iff.mpr hgt]
    · intro h
      rcases lt_trichotomy (deltaG3 lam) 0 with hlt | heq | hgt
      · linarith [hneg_iff.mp hlt]
      · exact heq
      · linarith [hpos_iff.mp hgt]
  exact ⟨hpos_iff, hzero_iff, hneg_iff⟩

/-- Sharp rational flip bracket for Family #3:
    `deltaG4n11 (-10004/10000) > 0`, `deltaG4n11 (-10003/10000) < 0`, `deltaG4n11 (-1) < 0`. -/
theorem deltaG4n11_flip_bracket :
    0 < deltaG4n11 (-10004 / 10000) ∧
    deltaG4n11 (-10003 / 10000) < 0 ∧
    deltaG4n11 (-1) < 0 := by
  have sqrt_lt : ∀ {x u : ℝ}, 0 ≤ x → 0 ≤ u → x < u ^ 2 → Real.sqrt x < u := by
    intro x u hx hu h
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have sqrt_gt : ∀ {x l : ℝ}, 0 ≤ x → 0 ≤ l → l ^ 2 < x → l < Real.sqrt x := by
    intro x l hx hl h
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · unfold deltaG4n11 eusEdgeWeight
    have h1 : (346363 : ℝ) / 100000 < Real.sqrt (20 + (-10004 / 10000) * 8) := by
      apply sqrt_gt <;> norm_num
    have h2 : Real.sqrt (10 + (-10004 / 10000) * 3) < (264553 : ℝ) / 100000 := by
      apply sqrt_lt <;> norm_num
    have h3 : Real.sqrt (25 + (-10004 / 10000) * 12) < (360489 : ℝ) / 100000 := by
      apply sqrt_lt <;> norm_num
    have h4 : Real.sqrt (32 + (-10004 / 10000) * 16) < (399920 : ℝ) / 100000 := by
      apply sqrt_lt <;> norm_num
    norm_num at *
    linarith
  · unfold deltaG4n11 eusEdgeWeight
    have h1 : Real.sqrt (20 + (-10003 / 10000) * 8) < (346376 : ℝ) / 100000 := by
      apply sqrt_lt <;> norm_num
    have h2 : (264558 : ℝ) / 100000 < Real.sqrt (10 + (-10003 / 10000) * 3) := by
      apply sqrt_gt <;> norm_num
    have h3 : (360505 : ℝ) / 100000 < Real.sqrt (25 + (-10003 / 10000) * 12) := by
      apply sqrt_gt <;> norm_num
    have h4 : (399939 : ℝ) / 100000 < Real.sqrt (32 + (-10003 / 10000) * 16) := by
      apply sqrt_gt <;> norm_num
    norm_num at *
    linarith
  · unfold deltaG4n11 eusEdgeWeight
    have h1 : Real.sqrt 12 < (346411 : ℝ) / 100000 := by apply sqrt_lt <;> norm_num
    have h2 : (264575 : ℝ) / 100000 < Real.sqrt 7 := by apply sqrt_gt <;> norm_num
    have h3 : (360555 : ℝ) / 100000 < Real.sqrt 13 := by apply sqrt_gt <;> norm_num
    have h4 : Real.sqrt 16 = 4 := by norm_num
    have he1 : (2 : ℝ) ^ 2 + 4 ^ 2 + -1 * 2 * 4 = 12 := by norm_num
    have he2 : (1 : ℝ) ^ 2 + 3 ^ 2 + -1 * 1 * 3 = 7 := by norm_num
    have he3 : (3 : ℝ) ^ 2 + 4 ^ 2 + -1 * 3 * 4 = 13 := by norm_num
    have he4 : (4 : ℝ) ^ 2 + 4 ^ 2 + -1 * 4 * 4 = 16 := by norm_num
    push_cast; rw [he1, he2, he3, he4, h4]; linarith

/-- **Positive half-line stability (`lam ≥ 0`)**: all three phase-transition swaps are
    strictly negative on `[0, ∞)` (including Sombor `lam = 0` and Euler–Sombor `lam = 1`). -/
theorem eus_unicyclic_swaps_neg_on_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    deltaG4 lam < 0 ∧ deltaG3 lam < 0 ∧ deltaG4n11 lam < 0 := by
  have hg4 : deltaG4 lam < 0 :=
    (deltaG4_sign_iff (by linarith)).2.2.mpr (by linarith [lambdaCritG4_bounds.2])
  have hg3 : deltaG3 lam < 0 :=
    (deltaG3_sign_iff (by linarith)).2.2.mpr (by linarith [lambdaCritG3_bounds.2])
  have hg4n11 : deltaG4n11 lam < 0 := by
    unfold deltaG4n11 eusEdgeWeight
    have hp24 : 0 < (20 : ℝ) + 8 * lam := by linarith
    have hp13 : 0 < (10 : ℝ) + 3 * lam := by linarith
    have hp34 : 0 < (25 : ℝ) + 12 * lam := by linarith
    have hp44 : 0 < (32 : ℝ) + 16 * lam := by linarith
    have hr24 : ((2 : ℝ) ^ 2 + 4 ^ 2 + lam * 2 * 4) = 20 + 8 * lam := by ring
    have hr13 : ((1 : ℝ) ^ 2 + 3 ^ 2 + lam * 1 * 3) = 10 + 3 * lam := by ring
    have hr34 : ((3 : ℝ) ^ 2 + 4 ^ 2 + lam * 3 * 4) = 25 + 12 * lam := by ring
    have hr44 : ((4 : ℝ) ^ 2 + 4 ^ 2 + lam * 4 * 4) = 32 + 16 * lam := by ring
    push_cast; rw [hr24, hr13, hr34, hr44]
    -- Use exact scaling lower bounds for λ ≥ 0:
    --   (25+12λ)/(20+8λ) ≥ 5/4,  (32+16λ)/(20+8λ) ≥ 8/5,  (10+3λ)/(20+8λ) ≥ 3/8,
    --   and 2*√(5/4) + √(8/5) + √(3/8) > 4.11 > 4.
    have h1 : Real.sqrt (5 / 4) * Real.sqrt (20 + 8 * lam) ≤ Real.sqrt (25 + 12 * lam) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (8 / 5) * Real.sqrt (20 + 8 * lam) ≤ Real.sqrt (32 + 16 * lam) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (3 / 8) * Real.sqrt (20 + 8 * lam) ≤ Real.sqrt (10 + 3 * lam) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hc1 : (111 / 100 : ℝ) < Real.sqrt (5 / 4) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 4 by norm_num), Real.sqrt_nonneg (5 / 4)]
    have hc2 : (126 / 100 : ℝ) < Real.sqrt (8 / 5) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 / 5 by norm_num), Real.sqrt_nonneg (8 / 5)]
    have hc3 : (61 / 100 : ℝ) < Real.sqrt (3 / 8) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 8 by norm_num), Real.sqrt_nonneg (3 / 8)]
    have ht : 0 < Real.sqrt (20 + 8 * lam) := Real.sqrt_pos.mpr hp24
    nlinarith
  exact ⟨hg4, hg3, hg4n11⟩

/-! ### Generic Grafted Chemical Unicyclic Family Builder (`n = n0 + 3 * m`) -/

/-- Symmetric Boolean adjacency predicate from a base edge list on `Fin n0`. -/
def adjListBool (n0 : ℕ) (es : List (ℕ × ℕ)) (u v : Fin n0) : Bool :=
  es.any fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

/-- Tail edge predicate grafting `m` claws `K_{1,3}` sequentially starting at leaf `n0 - 1`. -/
def tailAdjProp (n0 u v : ℕ) : Prop :=
  (n0 - 1 ≤ u ∧ (u - (n0 - 1)) % 3 = 0 ∧ u + 1 ≤ v ∧ v ≤ u + 3) ∨
  (n0 - 1 ≤ v ∧ (v - (n0 - 1)) % 3 = 0 ∧ v + 1 ≤ u ∧ u ≤ v + 3)

instance dec_tailAdjProp (n0 u v : ℕ) : Decidable (tailAdjProp n0 u v) :=
  inferInstanceAs (Decidable (
    (n0 - 1 ≤ u ∧ (u - (n0 - 1)) % 3 = 0 ∧ u + 1 ≤ v ∧ v ≤ u + 3) ∨
    (n0 - 1 ≤ v ∧ (v - (n0 - 1)) % 3 = 0 ∧ v + 1 ≤ u ∧ u ≤ v + 3)))

/-- Adjacency predicate for the `m`-th member of a grafted chemical unicyclic family. -/
def uniFamAdj (n0 : ℕ) (base : List (ℕ × ℕ)) (m : ℕ) (u v : Fin (n0 + 3 * m)) : Prop :=
  (if h : u.val < n0 ∧ v.val < n0 then
    adjListBool n0 base ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ = true
  else false) ∨ tailAdjProp n0 u.val v.val

instance dec_uniFamAdj (n0 : ℕ) (base : List (ℕ × ℕ)) (m : ℕ) (u v : Fin (n0 + 3 * m)) :
    Decidable (uniFamAdj n0 base m u v) :=
  inferInstanceAs (Decidable ((if h : u.val < n0 ∧ v.val < n0 then
    adjListBool n0 base ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ = true else false) ∨
    tailAdjProp n0 u.val v.val))

/-- Build `SimpleGraph (Fin (n0 + 3 * m))` from an irreflexive base edge list on `Fin n0`. -/
def buildUniGraph (n0 : ℕ) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ) :
    SimpleGraph (Fin (n0 + 3 * m)) where
  Adj := uniFamAdj n0 base m
  symm := ⟨fun u v h => by
    rcases h with hb | ht
    · left
      by_cases h1 : u.val < n0 ∧ v.val < n0
      · rw [dite_eq_left h1] at hb
        rw [dite_eq_left ⟨h1.2, h1.1⟩]
        have hsym : adjListBool n0 base ⟨u.val, h1.1⟩ ⟨v.val, h1.2⟩ =
            adjListBool n0 base ⟨v.val, h1.2⟩ ⟨u.val, h1.1⟩ := by
          unfold adjListBool
          congr 1; funext e
          dsimp
          rw [Bool.or_comm, Bool.and_comm (e.1 == u.val) (e.2 == v.val),
            Bool.and_comm (e.1 == v.val) (e.2 == u.val)]
        rwa [← hsym]
      · rw [dite_eq_right h1] at hb; cases hb
    · right; rcases ht with h | h
      · exact Or.inr h
      · exact Or.inl h⟩
  loopless := ⟨fun u h => by
    rcases h with hb | ht
    · by_cases h1 : u.val < n0 ∧ u.val < n0
      · rw [dite_eq_left h1] at hb
        rw [hirr ⟨u.val, h1.1⟩] at hb; cases hb
      · rw [dite_eq_right h1] at hb; cases hb
    · rcases ht with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ <;> omega⟩

instance decRel_buildUniGraph (n0 : ℕ) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ) :
    DecidableRel (buildUniGraph n0 base hirr m).Adj :=
  fun u v => dec_uniFamAdj n0 base m u v

private lemma uni_tail_reach_anchor (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ) :
    ∀ u : Fin (n0 + 3 * m), n0 - 1 ≤ u.val →
      (buildUniGraph n0 base hirr m).Reachable ⟨n0 - 1, by omega⟩ u := by
  intro u hu
  induction hk : u.val - (n0 - 1) using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    by_cases hk0 : k = 0
    · have : u = ⟨n0 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]
    · let r := (k - 1) % 3
      let pval := u.val - (r + 1)
      have hp_ge : n0 - 1 ≤ pval := by dsimp [pval, r]; omega
      have hp_lt : pval < n0 + 3 * m := by dsimp [pval, r]; omega
      have hpk : pval - (n0 - 1) < k := by dsimp [pval, r]; omega
      have hp_mod : (pval - (n0 - 1)) % 3 = 0 := by dsimp [pval, r]; omega
      have hstep : (buildUniGraph n0 base hirr m).Adj ⟨pval, hp_lt⟩ u := by
        right; left
        exact ⟨hp_ge, hp_mod, by dsimp [pval, r]; omega, by dsimp [pval, r]; omega⟩
      exact (ih (pval - (n0 - 1)) hpk ⟨pval, hp_lt⟩ hp_ge rfl).trans hstep.reachable

private lemma buildUniGraph_connected (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false)
    (hbase_reach : ∀ u : Fin n0,
      (buildUniGraph n0 base hirr 0).Reachable ⟨0, by omega⟩ u) (m : ℕ) :
    (buildUniGraph n0 base hirr m).Connected := by
  have hlift : ∀ {a b : Fin (n0 + 3 * 0)},
      (buildUniGraph n0 base hirr 0).Reachable a b →
      (buildUniGraph n0 base hirr m).Reachable ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
    intro a b hr
    obtain ⟨w⟩ := hr
    have hw : ∀ {x y : Fin (n0 + 3 * 0)},
        (buildUniGraph n0 base hirr 0).Walk x y →
        (buildUniGraph n0 base hirr m).Reachable ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
      intro x y p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hadj _ ih =>
        have hadj' : (buildUniGraph n0 base hirr m).Adj
            ⟨x.val, by have := x.isLt; omega⟩ ⟨y.val, by have := y.isLt; omega⟩ := by
          rcases hadj with hb | ht
          · left; exact hb
          · right; exact ht
        exact hadj'.reachable.trans ih
    exact hw w
  have hto0 : ∀ u : Fin (n0 + 3 * m),
      (buildUniGraph n0 base hirr m).Reachable ⟨0, by omega⟩ u := by
    intro u
    by_cases hu : u.val < n0
    · exact hlift (hbase_reach ⟨u.val, hu⟩)
    · have ha := hlift (hbase_reach ⟨n0 - 1, by omega⟩)
      exact ha.trans (uni_tail_reach_anchor n0 hn0 base hirr m u (by omega))
  exact {
    preconnected := fun u v => (hto0 u).symm.trans (hto0 v)
    nonempty := ⟨⟨0, by omega⟩⟩
  }

private lemma buildUniGraph_deg_eq (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ)
    (u : Fin (n0 + 3 * m)) :
    (buildUniGraph n0 base hirr m).degree u =
      (if h : u.val < n0 then
        (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
       else 1) +
      (if n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
       then 3 else 0) := by
  let G := buildUniGraph n0 base hirr m
  rw [← G.card_neighborFinset_eq_degree]
  let A : Finset (Fin (n0 + 3 * m)) :=
    if h : u.val < n0 then
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).image
        fun v => ⟨v.val, by omega⟩
    else {⟨u.val - ((u.val - (n0 - 1) - 1) % 3 + 1), by omega⟩}
  let B : Finset (Fin (n0 + 3 * m)) :=
    if h : n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m then
      {⟨u.val + 1, by omega⟩, ⟨u.val + 2, by omega⟩, ⟨u.val + 3, by omega⟩}
    else ∅
  have hnb : G.neighborFinset u = A ∪ B := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_union, A, B]
    change uniFamAdj n0 base m u v ↔ _
    unfold uniFamAdj tailAdjProp
    constructor
    · intro h
      rcases h with hb | ht
      · left
        by_cases huv : u.val < n0 ∧ v.val < n0
        · rw [dite_eq_left huv] at hb
          rw [dite_eq_left huv.1]
          refine mem_image.mpr ⟨⟨v.val, huv.2⟩, ?_, Fin.ext rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, hb⟩
        · rw [dite_eq_right huv] at hb; cases hb
      · rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · right
          have hc : n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m :=
            ⟨h1, h2, by omega⟩
          rw [dite_eq_left hc]
          have : v.val = u.val + 1 ∨ v.val = u.val + 2 ∨ v.val = u.val + 3 := by omega
          rcases this with hv | hv | hv <;> simp [Fin.ext_iff, hv]
        · left
          have hnot : ¬u.val < n0 := by omega
          rw [dite_eq_right hnot, mem_singleton]
          exact Fin.ext (by dsimp; omega)
    · intro h
      rcases h with hA | hB
      · by_cases hu : u.val < n0
        · rw [dite_eq_left hu] at hA
          obtain ⟨w, hw, hwv⟩ := mem_image.mp hA
          have hv_eq : v.val = w.val := by
            have := congr_arg Fin.val hwv; dsimp at this; exact this.symm
          have hv_lt : v.val < n0 := by rw [hv_eq]; exact w.isLt
          left; rw [dite_eq_left ⟨hu, hv_lt⟩]
          have hw' : (⟨v.val, hv_lt⟩ : Fin n0) = w := Fin.ext hv_eq
          rw [hw']; exact (mem_filter.mp hw).2
        · rw [dite_eq_right hu, mem_singleton] at hA
          right; right
          have hv : v.val = u.val - ((u.val - (n0 - 1) - 1) % 3 + 1) := by
            have := congr_arg Fin.val hA; dsimp at this; exact this
          exact ⟨by omega, by omega, by omega, by omega⟩
      · by_cases hc : n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
        · rw [dite_eq_left hc] at hB
          right; left
          simp only [mem_insert, mem_singleton, Fin.ext_iff] at hB
          exact ⟨hc.1, hc.2.1, by omega, by omega⟩
        · rw [dite_eq_right hc] at hB; simp at hB
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v hA hB
    simp only [A, B] at hA hB
    by_cases hc : n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
    · rw [dite_eq_left hc] at hB
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at hB
      by_cases hu : u.val < n0
      · rw [dite_eq_left hu] at hA
        obtain ⟨w, _, hwv⟩ := mem_image.mp hA
        have := congr_arg Fin.val hwv; dsimp at this; omega
      · rw [dite_eq_right hu, mem_singleton] at hA
        have := congr_arg Fin.val hA; dsimp at this; omega
    · rw [dite_eq_right hc] at hB; simp at hB
  have hcA : A.card = if h : u.val < n0 then
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
      else 1 := by
    simp only [A]
    by_cases hu : u.val < n0
    · rw [dite_eq_left hu, dite_eq_left hu]
      exact card_image_of_injective _ fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)
    · rw [dite_eq_right hu, dite_eq_right hu]; exact card_singleton _
  have hcB : B.card =
      if n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
      then 3 else 0 := by
    simp only [B]
    by_cases hc : n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
    · rw [dite_eq_left hc, ite_eq_left hc]
      have h12 : (⟨u.val + 1, by omega⟩ : Fin (n0 + 3 * m)) ≠ ⟨u.val + 2, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h13 : (⟨u.val + 1, by omega⟩ : Fin (n0 + 3 * m)) ≠ ⟨u.val + 3, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h23 : (⟨u.val + 2, by omega⟩ : Fin (n0 + 3 * m)) ≠ ⟨u.val + 3, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      rw [card_insert_of_notMem (by simp [h12, h13]),
        card_insert_of_notMem (by simp [h23]), card_singleton]
    · rw [dite_eq_right hc, ite_eq_right hc]; exact card_empty
  rw [hnb, card_union_of_disjoint hdisj, hcA, hcB]

private lemma buildUniGraph_edgeCard (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ)
    (hbase_sum : ∑ u : Fin n0,
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base u v = true).card = 2 * n0) :
    (buildUniGraph n0 base hirr m).edgeFinset.card = n0 + 3 * m := by
  let G := buildUniGraph n0 base hirr m
  have hhs := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin (n0 + 3 * m), G.degree u = 2 * (n0 + 3 * m) := by
    have hdegG : ∀ u : Fin (n0 + 3 * m), G.degree u =
        (if h : u.val < n0 then
          (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
         else 1) +
        (if n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
         then 3 else 0) := buildUniGraph_deg_eq n0 hn0 base hirr m
    simp_rw [hdegG]
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ u : Fin (n0 + 3 * m),
        (if h : u.val < n0 then
          (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
         else 1) = 2 * n0 + 3 * m := by
      have hpart : (Finset.univ : Finset (Fin (n0 + 3 * m))) =
          (Finset.univ.filter fun u => u.val < n0) ∪
          (Finset.univ.filter fun u => n0 ≤ u.val) := by
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and]
        exact iff_of_true trivial (lt_or_ge u.val n0)
      have hdisj : Disjoint (Finset.univ.filter fun u : Fin (n0 + 3 * m) => u.val < n0)
          (Finset.univ.filter fun u : Fin (n0 + 3 * m) => n0 ≤ u.val) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hL : ∑ u ∈ Finset.univ.filter (fun u : Fin (n0 + 3 * m) => u.val < n0),
          (if h : u.val < n0 then
            (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
           else 1) = 2 * n0 := by
        rw [← hbase_sum]
        refine Finset.sum_bij (fun u hu => ⟨u.val, (mem_filter.mp hu).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
        · intro i _
          exact ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩
        · intro u hu; exact dite_eq_left (mem_filter.mp hu).2
      have hR : ∑ u ∈ Finset.univ.filter (fun u : Fin (n0 + 3 * m) => n0 ≤ u.val),
          (if h : u.val < n0 then
            (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base ⟨u.val, h⟩ v = true).card
           else 1) = 3 * m := by
        calc _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin (n0 + 3 * m) => n0 ≤ u.val), 1 := by
              apply Finset.sum_congr rfl; intro u hu
              exact dite_eq_right (by have := (mem_filter.mp hu).2; omega)
          _ = (Finset.univ.filter fun u : Fin (n0 + 3 * m) => n0 ≤ u.val).card := by simp
          _ = 3 * m := by
              have hb : (Finset.univ.filter fun u : Fin (n0 + 3 * m) => n0 ≤ u.val).card =
                  (Finset.univ : Finset (Fin (3 * m))).card := by
                refine Finset.card_bij (fun u hu => ⟨u.val - n0, by
                  have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
                · intro _ _; exact mem_univ _
                · intro a ha b hb h
                  have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
                  exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
                · intro i _
                  exact ⟨⟨n0 + i.val, by omega⟩,
                    mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩
              rw [hb, Finset.card_univ, Fintype.card_fin]
      rw [hL, hR]
    have hs2 : ∑ u : Fin (n0 + 3 * m),
        (if n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
         then 3 else 0) = 3 * m := by
      let anchors : Finset (Fin (n0 + 3 * m)) := Finset.univ.filter fun u =>
        n0 - 1 ≤ u.val ∧ (u.val - (n0 - 1)) % 3 = 0 ∧ u.val + 3 < n0 + 3 * m
      have hcard : anchors.card = m := by
        have hb : anchors.card = (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun u hu => ⟨(u.val - (n0 - 1)) / 3, by
            have := (mem_filter.mp hu).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro a ha b hb h
            have ha' := (mem_filter.mp ha).2; have hb' := (mem_filter.mp hb).2
            exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
          · intro i _
            exact ⟨⟨n0 - 1 + 3 * i.val, by omega⟩,
              mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
        rw [hb, Finset.card_univ, Fintype.card_fin]
      calc _ = ∑ _u ∈ anchors, 3 := by
            dsimp only [anchors]; exact (Finset.sum_filter _ _).symm
        _ = 3 * m := by simp only [Finset.sum_const, smul_eq_mul, hcard]; ring
    rw [hs1, hs2]; ring
  change G.edgeFinset.card = n0 + 3 * m
  omega

private lemma buildUniGraph_index_eq (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (m : ℕ)
    (hanchor_deg :
      (Finset.univ.filter fun v : Fin n0 =>
        adjListBool n0 base ⟨n0 - 1, by omega⟩ v = true).card = 1)
    (hanchor_nb_deg : ∀ v : Fin n0,
      adjListBool n0 base ⟨n0 - 1, by omega⟩ v = true →
      (Finset.univ.filter fun w : Fin n0 => adjListBool n0 base v w = true).card = 4)
    (lam : ℝ) :
    varEUSIndex (buildUniGraph n0 base hirr m) lam =
      varEUSIndex (buildUniGraph n0 base hirr 0) lam +
      (m : ℝ) * (2 * eusEdgeWeight lam 1 4 + eusEdgeWeight lam 4 4) := by
  classical
  let Gm := buildUniGraph n0 base hirr m
  let G0 := buildUniGraph n0 base hirr 0
  let weight : ℕ → ℕ → ℝ := eusEdgeWeight lam
  have hwt_comm : ∀ a b, weight a b = weight b a := eusEdgeWeight_comm lam
  have hdeg_tail : ∀ (u : Fin (n0 + 3 * m)) (hu : u.val < n0), u.val ≠ n0 - 1 →
      Gm.degree u = G0.degree ⟨u.val, by omega⟩ := by
    intro u hu hne
    rw [buildUniGraph_deg_eq n0 hn0 base hirr m, buildUniGraph_deg_eq n0 hn0 base hirr 0]
    rw [dite_eq_left hu, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdeg_anchor_0 : G0.degree ⟨n0 - 1, by omega⟩ = 1 := by
    rw [buildUniGraph_deg_eq n0 hn0 base hirr 0]
    rw [dite_eq_left (by omega : n0 - 1 < n0), hanchor_deg, ite_eq_right (by omega)]
  have hdeg_anchor_m : ∀ (i : Fin m),
      Gm.degree ⟨n0 - 1 + 3 * i.val, by omega⟩ = 4 := by
    intro i
    rw [buildUniGraph_deg_eq n0 hn0 base hirr m]
    by_cases hi0 : i.val = 0
    · simp only [hi0, mul_zero, add_zero]
      rw [dite_eq_left (by omega : n0 - 1 < n0), hanchor_deg, ite_eq_left (by omega)]
    · have hnot : ¬(n0 - 1 + 3 * i.val < n0) := by omega
      have hcond : n0 - 1 ≤ n0 - 1 + 3 * i.val ∧
          (n0 - 1 + 3 * i.val - (n0 - 1)) % 3 = 0 ∧
          n0 - 1 + 3 * i.val + 3 < n0 + 3 * m := by omega
      rw [dite_eq_right hnot, ite_eq_left hcond]
  have hdeg_leaf_m : ∀ (i : Fin m) (off : Fin 2),
      Gm.degree ⟨n0 + 3 * i.val + off.val, by omega⟩ = 1 := by
    intro i off
    rw [buildUniGraph_deg_eq n0 hn0 base hirr m]
    have hnot : ¬(n0 + 3 * i.val + off.val < n0) := by omega
    have hcond : ¬(n0 - 1 ≤ n0 + 3 * i.val + off.val ∧
        (n0 + 3 * i.val + off.val - (n0 - 1)) % 3 = 0 ∧
        n0 + 3 * i.val + off.val + 3 < n0 + 3 * m) := by omega
    rw [dite_eq_right hnot, ite_eq_right hcond]
  have hdeg_last : Gm.degree ⟨n0 + 3 * m - 1, by omega⟩ = 1 := by
    rw [buildUniGraph_deg_eq n0 hn0 base hirr m]
    by_cases hm : m = 0
    · subst hm
      have heq : n0 + 3 * 0 - 1 = n0 - 1 := by omega
      simp only [heq]
      rw [dite_eq_left (by omega : n0 - 1 < n0), hanchor_deg, ite_eq_right (by omega)]
    · have hnot : ¬(n0 + 3 * m - 1 < n0) := by omega
      have hcond : ¬(n0 - 1 ≤ n0 + 3 * m - 1 ∧
          (n0 + 3 * m - 1 - (n0 - 1)) % 3 = 0 ∧
          n0 + 3 * m - 1 + 3 < n0 + 3 * m) := by omega
      rw [dite_eq_right hnot, ite_eq_right hcond]
  -- Partition E(Gm) into base edges (both endpoints < n0) and tail edges (at least one ≥ n0)
  let baseEm : Finset (Sym2 (Fin (n0 + 3 * m))) :=
    Gm.edgeFinset.filter fun e => Sym2.lift ⟨fun u v => u.val < n0 ∧ v.val < n0,
      fun _ _ => propext and_comm⟩ e
  let tailEm : Finset (Sym2 (Fin (n0 + 3 * m))) :=
    Gm.edgeFinset.filter fun e => ¬Sym2.lift ⟨fun u v => u.val < n0 ∧ v.val < n0,
      fun _ _ => propext and_comm⟩ e
  have hpart : Gm.edgeFinset = baseEm ∪ tailEm := (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint baseEm tailEm := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  let liftF {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (e : Sym2 (Fin k)) : ℝ :=
    Sym2.lift ⟨fun u v => weight (G.degree u) (G.degree v), fun u v => hwt_comm _ _⟩ e
  have hsplit : varEUSIndex Gm lam =
      (∑ e ∈ baseEm, liftF Gm e) + (∑ e ∈ tailEm, liftF Gm e) := by
    change ∑ e ∈ Gm.edgeFinset, liftF Gm e = _
    rw [hpart, Finset.sum_union hdisj]
  -- For m = 0, return rfl
  by_cases hm : m = 0
  · subst hm; simp
  -- Base edges: identical to G0 except the single anchor edge changes (1,4) -> (4,4)
  have hbase_diff : ∑ e ∈ baseEm, liftF Gm e =
      varEUSIndex G0 lam + (weight 4 4 - weight 1 4) := by
    let emb : Sym2 (Fin (n0 + 3 * 0)) → Sym2 (Fin (n0 + 3 * m)) :=
      Sym2.map fun u => ⟨u.val, by omega⟩
    have hemb_inj : Function.Injective emb := Sym2.map.injective fun a b h =>
      Fin.ext (by simpa using congr_arg Fin.val h)
    have himg : G0.edgeFinset.image emb = baseEm := by
      ext e
      refine Sym2.ind (fun u v => ?_) e
      simp only [baseEm, mem_image, mem_filter, mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.lift_mk]
      constructor
      · rintro ⟨e0, he0, heq⟩
        refine Sym2.ind (fun a b => ?_) e0 he0 heq
        intro hab hmap
        have hpair : (⟨a.val, by omega⟩ : Fin (n0 + 3 * m)) = u ∧
            (⟨b.val, by omega⟩ : Fin (n0 + 3 * m)) = v ∨
            (⟨a.val, by omega⟩ : Fin (n0 + 3 * m)) = v ∧
            (⟨b.val, by omega⟩ : Fin (n0 + 3 * m)) = u :=
          Sym2.eq_iff.mp hmap
        have hadj_ab : Gm.Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
          rcases hab with hb | ht
          · left; exact hb
          · right; exact ht
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj_ab, a.isLt, b.isLt⟩
        · exact ⟨hadj_ab.symm, b.isLt, a.isLt⟩
      · rintro ⟨huv, hu, hv⟩
        refine ⟨s(⟨u.val, by omega⟩, ⟨v.val, by omega⟩), ?_, by simp [emb]⟩
        rcases huv with hb | ht
        · left; exact hb
        · right; exact ht
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    have hanc_eq : (G0.edgeFinset.filter (fun e =>
        Sym2.lift ⟨fun a b => a.val = n0 - 1 ∨ b.val = n0 - 1,
          fun _ _ => propext or_comm⟩ e)).card = 1 := by
      have hex : ∃! w : Fin n0, adjListBool n0 base ⟨n0 - 1, by omega⟩ w = true := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hanchor_deg
        have hw_mem : w ∈ Finset.univ.filter
            (fun v : Fin n0 => adjListBool n0 base ⟨n0 - 1, by omega⟩ v = true) := by
          rw [hw]; exact mem_singleton_self w
        refine ⟨w, (mem_filter.mp hw_mem).2, fun y hy => ?_⟩
        have hy_mem : y ∈ ({w} : Finset (Fin n0)) := by
          rw [← hw]; exact mem_filter.mpr ⟨mem_univ y, hy⟩
        exact mem_singleton.mp hy_mem
      obtain ⟨w, hw, hw_uniq⟩ := hex
      have hset : G0.edgeFinset.filter (fun e =>
          Sym2.lift ⟨fun a b => a.val = n0 - 1 ∨ b.val = n0 - 1,
            fun _ _ => propext or_comm⟩ e) =
          {s(⟨n0 - 1, by omega⟩, ⟨w.val, by omega⟩)} := by
        ext e
        refine Sym2.ind (fun a b => ?_) e
        simp only [mem_filter, mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.lift_mk,
          mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hab, ha | hb⟩
          · left
            have ha' : a = ⟨n0 - 1, by omega⟩ := Fin.ext ha
            have hb_adj : adjListBool n0 base ⟨n0 - 1, by omega⟩
                ⟨b.val, by omega⟩ = true := by
              rcases hab with hbase | ht
              · rw [dite_eq_left ⟨by omega, by omega⟩] at hbase
                simpa [ha] using hbase
              · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
            exact ⟨ha', Fin.ext (congr_arg Fin.val (hw_uniq ⟨b.val, by omega⟩ hb_adj))⟩
          · right
            have hb' : b = ⟨n0 - 1, by omega⟩ := Fin.ext hb
            have ha_adj : adjListBool n0 base ⟨n0 - 1, by omega⟩
                ⟨a.val, by omega⟩ = true := by
              have hba := hab.symm
              rcases hba with hbase | ht
              · rw [dite_eq_left ⟨by omega, by omega⟩] at hbase
                simpa [hb] using hbase
              · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
            exact ⟨Fin.ext (congr_arg Fin.val (hw_uniq ⟨a.val, by omega⟩ ha_adj)), hb'⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · refine ⟨Or.inl ?_, Or.inl rfl⟩
            rw [dite_eq_left ⟨by omega, w.isLt⟩]; exact hw
          · refine ⟨Or.inl ?_, Or.inr rfl⟩
            rw [dite_eq_left ⟨w.isLt, by omega⟩]
            have hsym : adjListBool n0 base ⟨n0 - 1, by omega⟩ w =
                adjListBool n0 base w ⟨n0 - 1, by omega⟩ := by
              unfold adjListBool; congr 1; funext e; dsimp
              rw [Bool.or_comm, Bool.and_comm (e.1 == n0 - 1) (e.2 == w.val),
                Bool.and_comm (e.1 == w.val) (e.2 == n0 - 1)]
            rw [← hsym]; exact hw
      rw [hset, card_singleton]
    have hanc_mem : ∃ e0 ∈ G0.edgeFinset,
        (Sym2.lift ⟨fun a b => a.val = n0 - 1 ∨ b.val = n0 - 1,
          fun _ _ => propext or_comm⟩ e0) ∧
        liftF Gm (emb e0) = weight 4 4 ∧
        liftF G0 e0 = weight 1 4 := by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hanchor_deg
      have hwa : adjListBool n0 base ⟨n0 - 1, by omega⟩ w = true := by
        have hw_mem : w ∈ Finset.univ.filter
            (fun v : Fin n0 => adjListBool n0 base ⟨n0 - 1, by omega⟩ v = true) := by
          rw [hw]; exact mem_singleton_self w
        exact (mem_filter.mp hw_mem).2
      have hdw : (Finset.univ.filter fun z : Fin n0 => adjListBool n0 base w z = true).card = 4 :=
        hanchor_nb_deg w hwa
      have hw_ne : w.val ≠ n0 - 1 := by
        intro h; have : w = ⟨n0 - 1, by omega⟩ := Fin.ext h
        rw [this, hirr] at hwa; cases hwa
      let e0 : Sym2 (Fin (n0 + 3 * 0)) := s(⟨n0 - 1, by omega⟩, ⟨w.val, by omega⟩)
      refine ⟨e0, ?_, Or.inl rfl, ?_, ?_⟩
      · simp only [e0, mem_edgeFinset, SimpleGraph.mem_edgeSet]
        left; rw [dite_eq_left ⟨by omega, w.isLt⟩]; exact hwa
      · change weight (Gm.degree ⟨n0 - 1, by omega⟩) (Gm.degree ⟨w.val, by omega⟩) =
            weight 4 4
        have hd1 : Gm.degree ⟨n0 - 1, by omega⟩ = 4 := by
          simpa using hdeg_anchor_m ⟨0, by omega⟩
        have hd2 : Gm.degree ⟨w.val, by omega⟩ = 4 := by
          rw [hdeg_tail ⟨w.val, by omega⟩ w.isLt hw_ne,
            buildUniGraph_deg_eq n0 hn0 base hirr 0]
          simp [w.isLt, show ¬(n0 - 1 ≤ w.val) by omega, hdw]
        rw [hd1, hd2]
      · change weight (G0.degree ⟨n0 - 1, by omega⟩) (G0.degree ⟨w.val, by omega⟩) =
            weight 1 4
        have hd2 : G0.degree ⟨w.val, by omega⟩ = 4 := by
          rw [buildUniGraph_deg_eq n0 hn0 base hirr 0]
          simp [w.isLt, show ¬(n0 - 1 ≤ w.val) by omega, hdw]
        rw [hdeg_anchor_0, hd2]
    obtain ⟨e0, he0_mem, he0_anc, he0_m, he0_0⟩ := hanc_mem
    have hother : ∀ e ∈ G0.edgeFinset.erase e0, liftF Gm (emb e) = liftF G0 e := by
      intro e he
      have hne : e ≠ e0 := (mem_erase.mp he).1
      have hmem : e ∈ G0.edgeFinset := (mem_erase.mp he).2
      have hnot_anc : ¬Sym2.lift ⟨fun a b => a.val = n0 - 1 ∨ b.val = n0 - 1,
          fun _ _ => propext or_comm⟩ e := by
        intro hanc
        let F := G0.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun a b => a.val = n0 - 1 ∨ b.val = n0 - 1,
            fun _ _ => propext or_comm⟩ e
        have hm1 : e ∈ F := mem_filter.mpr ⟨hmem, hanc⟩
        have hm2 : e0 ∈ F := mem_filter.mpr ⟨he0_mem, he0_anc⟩
        exact hne (Finset.card_le_one.mp (le_of_eq hanc_eq) e hm1 e0 hm2)
      refine Sym2.ind (fun a b => ?_) e hnot_anc
      intro hna
      have ha_ne : a.val ≠ n0 - 1 := fun h => hna (Or.inl h)
      have hb_ne : b.val ≠ n0 - 1 := fun h => hna (Or.inr h)
      change weight (Gm.degree ⟨a.val, by have := a.isLt; omega⟩)
          (Gm.degree ⟨b.val, by have := b.isLt; omega⟩) =
        weight (G0.degree a) (G0.degree b)
      rw [hdeg_tail ⟨a.val, by have := a.isLt; omega⟩ (by have := a.isLt; omega) ha_ne,
        hdeg_tail ⟨b.val, by have := b.isLt; omega⟩ (by have := b.isLt; omega) hb_ne]
    rw [← Finset.add_sum_erase _ _ he0_mem,
      show varEUSIndex G0 lam = liftF G0 e0 + ∑ e ∈ G0.edgeFinset.erase e0, liftF G0 e from
        (Finset.add_sum_erase _ _ he0_mem).symm,
      Finset.sum_congr rfl hother, he0_m, he0_0]
    ring
  -- Tail edges: for each i ∈ Fin m, 3 edges from anchor (n0-1+3*i) to children +1, +2, +3
  have htail_sum : ∑ e ∈ tailEm, liftF Gm e =
      (m : ℝ) * (2 * weight 1 4 + weight 4 4) - (weight 4 4 - weight 1 4) := by
    let fE : Fin m × Fin 3 → Sym2 (Fin (n0 + 3 * m)) := fun p =>
      s(⟨n0 - 1 + 3 * p.1.val, by have := p.1.isLt; omega⟩,
        ⟨n0 + 3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩)
    have hfE_inj : Function.Injective fE := by
      intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
      have hp := Sym2.eq_iff.mp h
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := congr_arg Fin.val h1; have e2 := congr_arg Fin.val h2
        change n0 - 1 + 3 * i1.val = n0 - 1 + 3 * i2.val at e1
        change n0 + 3 * i1.val + j1.val = n0 + 3 * i2.val + j2.val at e2
        exact Prod.ext (Fin.ext (by change i1.val = i2.val; omega))
          (Fin.ext (by change j1.val = j2.val; omega))
      · have e1 := congr_arg Fin.val h1; have e2 := congr_arg Fin.val h2
        change n0 - 1 + 3 * i1.val = n0 + 3 * i2.val + j2.val at e1
        change n0 + 3 * i1.val + j1.val = n0 - 1 + 3 * i2.val at e2
        omega
    have himg : (Finset.univ : Finset (Fin m × Fin 3)).image fE = tailEm := by
      ext e
      refine Sym2.ind (fun u v => ?_) e
      simp only [tailEm, mem_image, mem_univ, true_and, mem_filter, mem_edgeFinset,
        SimpleGraph.mem_edgeSet, Sym2.lift_mk]
      constructor
      · rintro ⟨⟨i, j⟩, heq⟩
        have hi := i.isLt; have hj := j.isLt
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · have e1 := congr_arg Fin.val hu; have e2 := congr_arg Fin.val hv
          dsimp [fE] at e1 e2
          refine ⟨Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), ?_⟩
          intro ⟨_, h2⟩; omega
        · have e1 := congr_arg Fin.val hu; have e2 := congr_arg Fin.val hv
          dsimp [fE] at e1 e2
          refine ⟨Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩), ?_⟩
          intro ⟨h1, _⟩; omega
      · rintro ⟨huv, hnot⟩
        rcases huv with hb | ht
        · by_cases h1 : u.val < n0 ∧ v.val < n0
          · exact absurd h1 hnot
          · rw [dite_eq_right h1] at hb; cases hb
        · rcases ht with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
          · refine ⟨(⟨(u.val - (n0 - 1)) / 3, by omega⟩,
              ⟨v.val - u.val - 1, by omega⟩), ?_⟩
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; omega),
              Fin.ext (by dsimp; omega)⟩)
          · refine ⟨(⟨(v.val - (n0 - 1)) / 3, by omega⟩,
              ⟨u.val - v.val - 1, by omega⟩), ?_⟩
            exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; omega),
              Fin.ext (by dsimp; omega)⟩)
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => hfE_inj h), Fintype.sum_prod_type]
    have hstep : ∀ i : Fin m,
        ∑ j : Fin 3, liftF Gm (fE (i, j)) =
          2 * weight 1 4 +
            (if i.val + 1 < m then weight 4 4 else weight 1 4) := by
      intro i
      rw [Fin.sum_univ_three]
      have h0 : liftF Gm (fE (i, 0)) = weight 1 4 := by
        change weight (Gm.degree ⟨n0 - 1 + 3 * i.val, by omega⟩)
          (Gm.degree ⟨n0 + 3 * i.val + 0, by omega⟩) = weight 1 4
        rw [hdeg_anchor_m i, show Gm.degree ⟨n0 + 3 * i.val + 0, by omega⟩ = 1 from
          hdeg_leaf_m i 0, hwt_comm]
      have h1 : liftF Gm (fE (i, 1)) = weight 1 4 := by
        change weight (Gm.degree ⟨n0 - 1 + 3 * i.val, by omega⟩)
          (Gm.degree ⟨n0 + 3 * i.val + 1, by omega⟩) = weight 1 4
        rw [hdeg_anchor_m i, show Gm.degree ⟨n0 + 3 * i.val + 1, by omega⟩ = 1 from
          hdeg_leaf_m i 1, hwt_comm]
      have h2 : liftF Gm (fE (i, 2)) =
          if i.val + 1 < m then weight 4 4 else weight 1 4 := by
        change weight (Gm.degree ⟨n0 - 1 + 3 * i.val, by omega⟩)
          (Gm.degree ⟨n0 + 3 * i.val + 2, by omega⟩) = _
        rw [hdeg_anchor_m i]
        split_ifs with hlt
        · have heq : (⟨n0 + 3 * i.val + 2, by omega⟩ : Fin (n0 + 3 * m)) =
              ⟨n0 - 1 + 3 * (i.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hdeg_anchor_m ⟨i.val + 1, hlt⟩]
        · have heq : (⟨n0 + 3 * i.val + 2, by omega⟩ : Fin (n0 + 3 * m)) =
              ⟨n0 + 3 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hdeg_last, hwt_comm]
      rw [h0, h1, h2]; ring
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hlast_split :
        ∑ i : Fin m, (if i.val + 1 < m then weight 4 4 else weight 1 4) =
          (m : ℝ) * weight 4 4 - (weight 4 4 - weight 1 4) := by
      let last : Fin m := ⟨m - 1, by omega⟩
      rw [← Finset.add_sum_erase _ _ (mem_univ last)]
      have hl : (if last.val + 1 < m then weight 4 4 else weight 1 4) = weight 1 4 := by
        simp [last, show ¬(m - 1 + 1 < m) by omega]
      have hrest : ∑ i ∈ Finset.univ.erase last,
          (if i.val + 1 < m then weight 4 4 else weight 1 4) =
          ((m - 1 : ℕ) : ℝ) * weight 4 4 := by
        calc _ = ∑ _i ∈ Finset.univ.erase last, weight 4 4 := by
              apply Finset.sum_congr rfl; intro i hi
              have hne : i.val ≠ m - 1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
              simp [show i.val + 1 < m by omega]
          _ = ((Finset.univ.erase last).card : ℝ) * weight 4 4 := by simp [nsmul_eq_mul]
          _ = ((m - 1 : ℕ) : ℝ) * weight 4 4 := by
              simp [card_erase_of_mem, Fintype.card_fin]
      rw [hl, hrest, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
    rw [hlast_split]; ring
  rw [hsplit, hbase_diff, htail_sum]; ring

/-! ### Explicit Base Graphs & Infinite Families -/

/-- Base graph `U1_g4` (`n = 12, g = 4`, `8×(1,4) + 4×(4,4)`). -/
def edgesU1G4 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 0),
   (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (2, 9), (3, 10), (3, 11)]

/-- Base graph `ULam_g4` (`n = 12, g = 4`, `6×(1,4) + 6×(2,4)`). -/
def edgesULamG4 : List (ℕ × ℕ) :=
  [(0, 2), (2, 1), (1, 3), (3, 0),
   (0, 4), (4, 5),
   (0, 6), (1, 7), (1, 8), (5, 9), (5, 10), (5, 11)]

/-- Base graph `U1_g3` (`n = 11, g = 3`, `7×(1,4) + 3×(3,4) + 1×(4,4)`). -/
def edgesU1G3 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (2, 3),
   (0, 4), (0, 5), (1, 6), (1, 7), (3, 8), (3, 9), (3, 10)]

/-- Base graph `ULam_g3` (`n = 11, g = 3`, `6×(1,4) + 4×(2,4) + 1×(4,4)`). -/
def edgesULamG3 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4),
   (0, 5), (1, 6), (1, 7), (4, 8), (4, 9), (4, 10)]

/-- Base graph `U1_g4n11` (`n = 11, g = 4`, `1×(1,3) + 6×(1,4) + 2×(3,4) + 2×(4,4)`). -/
def edgesU1G4n11 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 0),
   (3, 4), (0, 5), (0, 6), (1, 7), (1, 8), (2, 9), (2, 10)]

/-- Base graph `ULam_g4n11` (`n = 11, g = 4`, `6×(1,4) + 4×(2,4) + 1×(4,4)`). -/
def edgesULamG4n11 : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4),
   (0, 5), (2, 6), (2, 7), (4, 8), (4, 9), (4, 10)]

lemma hirr_U1G4 : ∀ u : Fin 12, adjListBool 12 edgesU1G4 u u = false := by decide
lemma hirr_ULamG4 : ∀ u : Fin 12, adjListBool 12 edgesULamG4 u u = false := by decide
lemma hirr_U1G3 : ∀ u : Fin 11, adjListBool 11 edgesU1G3 u u = false := by decide
lemma hirr_ULamG3 : ∀ u : Fin 11, adjListBool 11 edgesULamG3 u u = false := by decide
lemma hirr_U1G4n11 : ∀ u : Fin 11, adjListBool 11 edgesU1G4n11 u u = false := by decide
lemma hirr_ULamG4n11 :
    ∀ u : Fin 11, adjListBool 11 edgesULamG4n11 u u = false := by decide

/-- Family #1 maximizer for `lam > lambdaCritG4` (`g = 4`, `n = 12 + 3*m`). -/
def u1G4Fam (m : ℕ) : SimpleGraph (Fin (12 + 3 * m)) :=
  buildUniGraph 12 edgesU1G4 hirr_U1G4 m

/-- Family #1 maximizer for `lam < lambdaCritG4` (`g = 4`, `n = 12 + 3*m`). -/
def uLamG4Fam (m : ℕ) : SimpleGraph (Fin (12 + 3 * m)) :=
  buildUniGraph 12 edgesULamG4 hirr_ULamG4 m

/-- Family #2 maximizer for `lam > lambdaCritG3` (`g = 3`, `n = 11 + 3*m`). -/
def u1G3Fam (m : ℕ) : SimpleGraph (Fin (11 + 3 * m)) :=
  buildUniGraph 11 edgesU1G3 hirr_U1G3 m

/-- Family #2 maximizer for `lam < lambdaCritG3` (`g = 3`, `n = 11 + 3*m`). -/
def uLamG3Fam (m : ℕ) : SimpleGraph (Fin (11 + 3 * m)) :=
  buildUniGraph 11 edgesULamG3 hirr_ULamG3 m

/-- Family #3 maximizer at `lam = 1` (`g = 4`, `n = 11 + 3*m`). -/
def u1G4n11Fam (m : ℕ) : SimpleGraph (Fin (11 + 3 * m)) :=
  buildUniGraph 11 edgesU1G4n11 hirr_U1G4n11 m

/-- Family #3 maximizer below `-1.0004` (`g = 4`, `n = 11 + 3*m`). -/
def uLamG4n11Fam (m : ℕ) : SimpleGraph (Fin (11 + 3 * m)) :=
  buildUniGraph 11 edgesULamG4n11 hirr_ULamG4n11 m

instance decRel_u1G4Fam (m : ℕ) : DecidableRel (u1G4Fam m).Adj :=
  decRel_buildUniGraph 12 edgesU1G4 hirr_U1G4 m
instance decRel_uLamG4Fam (m : ℕ) : DecidableRel (uLamG4Fam m).Adj :=
  decRel_buildUniGraph 12 edgesULamG4 hirr_ULamG4 m
instance decRel_u1G3Fam (m : ℕ) : DecidableRel (u1G3Fam m).Adj :=
  decRel_buildUniGraph 11 edgesU1G3 hirr_U1G3 m
instance decRel_uLamG3Fam (m : ℕ) : DecidableRel (uLamG3Fam m).Adj :=
  decRel_buildUniGraph 11 edgesULamG3 hirr_ULamG3 m
instance decRel_u1G4n11Fam (m : ℕ) : DecidableRel (u1G4n11Fam m).Adj :=
  decRel_buildUniGraph 11 edgesU1G4n11 hirr_U1G4n11 m
instance decRel_uLamG4n11Fam (m : ℕ) : DecidableRel (uLamG4n11Fam m).Adj :=
  decRel_buildUniGraph 11 edgesULamG4n11 hirr_ULamG4n11 m

private lemma reach_of_dist2 {n0 : ℕ} {base : List (ℕ × ℕ)}
    {hirr : ∀ u : Fin n0, adjListBool n0 base u u = false}
    (h : ∀ u : Fin n0, u.val = 0 ∨
      adjListBool n0 base ⟨0, by cases u; omega⟩ u = true ∨
      ∃ w : Fin n0, adjListBool n0 base ⟨0, by cases u; omega⟩ w = true ∧
        adjListBool n0 base w u = true)
    (u : Fin n0) (hn0 : 0 < n0) :
    (buildUniGraph n0 base hirr 0).Reachable ⟨0, by omega⟩ u := by
  rcases h u with h0 | h1 | ⟨w, hw1, hw2⟩
  · have : u = ⟨0, by omega⟩ := Fin.ext h0; rw [this]
  · exact (show (buildUniGraph n0 base hirr 0).Adj ⟨0, by omega⟩ u by
      left; rw [dite_eq_left ⟨hn0, u.isLt⟩]; exact h1).reachable
  · have a1 : (buildUniGraph n0 base hirr 0).Adj ⟨0, by omega⟩ ⟨w.val, by omega⟩ := by
      left; rw [dite_eq_left ⟨hn0, w.isLt⟩]; exact hw1
    have a2 : (buildUniGraph n0 base hirr 0).Adj ⟨w.val, by omega⟩ u := by
      left; rw [dite_eq_left ⟨w.isLt, u.isLt⟩]; exact hw2
    exact a1.reachable.trans a2.reachable

private lemma reach_of_dist3 {n0 : ℕ} {base : List (ℕ × ℕ)}
    {hirr : ∀ u : Fin n0, adjListBool n0 base u u = false}
    (h : ∀ u : Fin n0, u.val = 0 ∨
      adjListBool n0 base ⟨0, by cases u; omega⟩ u = true ∨
      (∃ w : Fin n0, adjListBool n0 base ⟨0, by cases u; omega⟩ w = true ∧
        adjListBool n0 base w u = true) ∨
      (∃ w z : Fin n0, adjListBool n0 base ⟨0, by cases u; omega⟩ w = true ∧
        adjListBool n0 base w z = true ∧ adjListBool n0 base z u = true))
    (u : Fin n0) (hn0 : 0 < n0) :
    (buildUniGraph n0 base hirr 0).Reachable ⟨0, by omega⟩ u := by
  rcases h u with h0 | h1 | ⟨w, hw1, hw2⟩ | ⟨w, z, hw1, hw2, hw3⟩
  · have : u = ⟨0, by omega⟩ := Fin.ext h0; rw [this]
  · exact (show (buildUniGraph n0 base hirr 0).Adj ⟨0, by omega⟩ u by
      left; rw [dite_eq_left ⟨hn0, u.isLt⟩]; exact h1).reachable
  · have a1 : (buildUniGraph n0 base hirr 0).Adj ⟨0, by omega⟩ ⟨w.val, by omega⟩ := by
      left; rw [dite_eq_left ⟨hn0, w.isLt⟩]; exact hw1
    have a2 : (buildUniGraph n0 base hirr 0).Adj ⟨w.val, by omega⟩ u := by
      left; rw [dite_eq_left ⟨w.isLt, u.isLt⟩]; exact hw2
    exact a1.reachable.trans a2.reachable
  · have a1 : (buildUniGraph n0 base hirr 0).Adj ⟨0, by omega⟩ ⟨w.val, by omega⟩ := by
      left; rw [dite_eq_left ⟨hn0, w.isLt⟩]; exact hw1
    have a2 : (buildUniGraph n0 base hirr 0).Adj ⟨w.val, by omega⟩ ⟨z.val, by omega⟩ := by
      left; rw [dite_eq_left ⟨w.isLt, z.isLt⟩]; exact hw2
    have a3 : (buildUniGraph n0 base hirr 0).Adj ⟨z.val, by omega⟩ u := by
      left; rw [dite_eq_left ⟨z.isLt, u.isLt⟩]; exact hw3
    exact a1.reachable.trans (a2.reachable.trans a3.reachable)

private lemma fam_isChemUnicyclic_aux (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false)
    (hreach : ∀ u : Fin n0, (buildUniGraph n0 base hirr 0).Reachable ⟨0, by omega⟩ u)
    (hdeg_le : ∀ u : Fin n0,
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base u v = true).card ≤ 4)
    (hanc_deg : (Finset.univ.filter fun v : Fin n0 =>
      adjListBool n0 base ⟨n0 - 1, by omega⟩ v = true).card = 1)
    (hbase_sum : ∑ u : Fin n0,
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base u v = true).card = 2 * n0)
    (m : ℕ) :
    IsChemUnicyclic (buildUniGraph n0 base hirr m) := by
  refine ⟨buildUniGraph_connected n0 hn0 base hirr hreach m, ?_,
    buildUniGraph_edgeCard n0 hn0 base hirr m hbase_sum⟩
  intro u
  rw [buildUniGraph_deg_eq n0 hn0 base hirr m u]
  by_cases hu : u.val < n0
  · by_cases ha : u.val = n0 - 1
    · have : (⟨u.val, hu⟩ : Fin n0) = ⟨n0 - 1, by omega⟩ := Fin.ext ha
      rw [dite_eq_left hu, this, hanc_deg]; split_ifs <;> omega
    · rw [dite_eq_left hu, ite_eq_right (by omega), add_zero]
      exact hdeg_le ⟨u.val, hu⟩
  · rw [dite_eq_right hu]; split_ifs <;> omega

private lemma fam_triangleFree_aux (n0 : ℕ) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false)
    (htf : ∀ a b c : Fin n0,
      adjListBool n0 base a b = true → adjListBool n0 base b c = true →
      adjListBool n0 base a c = false)
    (m : ℕ) :
    TriangleFree (buildUniGraph n0 base hirr m) := by
  intro a b c hab hbc hac
  have tail_parent_uniq : ∀ {x y z : ℕ},
      n0 - 1 ≤ y → (y - (n0 - 1)) % 3 = 0 → y + 1 ≤ x → x ≤ y + 3 →
      n0 - 1 ≤ z → (z - (n0 - 1)) % 3 = 0 → z + 1 ≤ x → x ≤ z + 3 → y = z := by
    intro x y z _ _ _ _ _ _ _ _; omega
  -- In a triangle, at least one vertex has maximum index w; both its neighbors cannot be
  -- strictly larger tail children of w, and if w ≥ n0 its unique smaller neighbor is its parent.
  have hno_max : ∀ x y z : Fin (n0 + 3 * m),
      (buildUniGraph n0 base hirr m).Adj x y →
      (buildUniGraph n0 base hirr m).Adj y z →
      (buildUniGraph n0 base hirr m).Adj x z →
      y.val ≤ x.val → z.val ≤ x.val → False := by
    intro x y z hxy hyz hxz hyx hzx
    by_cases hx : x.val < n0
    · have hy : y.val < n0 := by omega
      have hz : z.val < n0 := by omega
      have ab : adjListBool n0 base ⟨x.val, hx⟩ ⟨y.val, hy⟩ = true := by
        rcases hxy with hb | ht
        · rw [dite_eq_left ⟨hx, hy⟩] at hb; exact hb
        · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
      have bc : adjListBool n0 base ⟨y.val, hy⟩ ⟨z.val, hz⟩ = true := by
        rcases hyz with hb | ht
        · rw [dite_eq_left ⟨hy, hz⟩] at hb; exact hb
        · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
      have ac : adjListBool n0 base ⟨x.val, hx⟩ ⟨z.val, hz⟩ = true := by
        rcases hxz with hb | ht
        · rw [dite_eq_left ⟨hx, hz⟩] at hb; exact hb
        · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
      rw [htf ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ ab bc] at ac; cases ac
    · have hy_p : n0 - 1 ≤ y.val ∧ (y.val - (n0 - 1)) % 3 = 0 ∧
          y.val + 1 ≤ x.val ∧ x.val ≤ y.val + 3 := by
        rcases hxy with hb | ht
        · by_cases h1 : x.val < n0 ∧ y.val < n0
          · exact absurd h1.1 hx
          · rw [dite_eq_right h1] at hb; cases hb
        · rcases ht with ⟨_, _, h3, _⟩ | h <;> [omega; exact h]
      have hz_p : n0 - 1 ≤ z.val ∧ (z.val - (n0 - 1)) % 3 = 0 ∧
          z.val + 1 ≤ x.val ∧ x.val ≤ z.val + 3 := by
        rcases hxz with hb | ht
        · by_cases h1 : x.val < n0 ∧ z.val < n0
          · exact absurd h1.1 hx
          · rw [dite_eq_right h1] at hb; cases hb
        · rcases ht with ⟨_, _, h3, _⟩ | h <;> [omega; exact h]
      have heq : y = z := Fin.ext (by omega)
      subst heq
      exact (buildUniGraph n0 base hirr m).loopless.irrefl y hyz
  by_cases h1 : b.val ≤ a.val ∧ c.val ≤ a.val
  · exact hno_max a b c hab hbc hac h1.1 h1.2
  · by_cases h2 : a.val ≤ b.val ∧ c.val ≤ b.val
    · exact hno_max b a c hab.symm hac hbc h2.1 h2.2
    · exact hno_max c a b hac.symm hab hbc.symm (by omega) (by omega)

/-- All members of Family #1 are chemical unicyclic graphs (`Δ ≤ 4`, `#E = n`, connected). -/
theorem u1G4Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (u1G4Fam m) :=
  fam_isChemUnicyclic_aux 12 (by omega) edgesU1G4 hirr_U1G4
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

theorem uLamG4Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (uLamG4Fam m) :=
  fam_isChemUnicyclic_aux 12 (by omega) edgesULamG4 hirr_ULamG4
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

/-- All members of Family #2 are chemical unicyclic graphs (`Δ ≤ 4`, `#E = n`, connected). -/
theorem u1G3Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (u1G3Fam m) :=
  fam_isChemUnicyclic_aux 11 (by omega) edgesU1G3 hirr_U1G3
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

theorem uLamG3Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (uLamG3Fam m) :=
  fam_isChemUnicyclic_aux 11 (by omega) edgesULamG3 hirr_ULamG3
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

/-- All members of Family #3 are chemical unicyclic graphs (`Δ ≤ 4`, `#E = n`, connected). -/
theorem u1G4n11Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (u1G4n11Fam m) :=
  fam_isChemUnicyclic_aux 11 (by omega) edgesU1G4n11 hirr_U1G4n11
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

theorem uLamG4n11Fam_isChemUnicyclic (m : ℕ) : IsChemUnicyclic (uLamG4n11Fam m) :=
  fam_isChemUnicyclic_aux 11 (by omega) edgesULamG4n11 hirr_ULamG4n11
    (fun u => reach_of_dist3 (by decide) u (by omega))
    (by decide) (by decide) (by decide) m

/-- Family #1 and #3 are triangle-free (girth `4`). -/
theorem u1G4Fam_girth4 (m : ℕ) :
    TriangleFree (u1G4Fam m) ∧
    (u1G4Fam m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (u1G4Fam m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (u1G4Fam m).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ ∧
    (u1G4Fam m).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ :=
  ⟨fam_triangleFree_aux 12 edgesU1G4 hirr_U1G4 (by decide) m,
    Or.inl (by simp [adjListBool, edgesU1G4]),
    Or.inl (by simp [adjListBool, edgesU1G4]),
    Or.inl (by simp [adjListBool, edgesU1G4]),
    Or.inl (by simp [adjListBool, edgesU1G4])⟩

theorem uLamG4Fam_girth4 (m : ℕ) :
    TriangleFree (uLamG4Fam m) ∧
    (uLamG4Fam m).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
    (uLamG4Fam m).Adj ⟨2, by omega⟩ ⟨1, by omega⟩ ∧
    (uLamG4Fam m).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ ∧
    (uLamG4Fam m).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ :=
  ⟨fam_triangleFree_aux 12 edgesULamG4 hirr_ULamG4 (by decide) m,
    Or.inl (by simp [adjListBool, edgesULamG4]),
    Or.inl (by simp [adjListBool, edgesULamG4]),
    Or.inl (by simp [adjListBool, edgesULamG4]),
    Or.inl (by simp [adjListBool, edgesULamG4])⟩

theorem u1G4n11Fam_girth4 (m : ℕ) :
    TriangleFree (u1G4n11Fam m) ∧
    (u1G4n11Fam m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (u1G4n11Fam m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (u1G4n11Fam m).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ ∧
    (u1G4n11Fam m).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ :=
  ⟨fam_triangleFree_aux 11 edgesU1G4n11 hirr_U1G4n11 (by decide) m,
    Or.inl (by simp [adjListBool, edgesU1G4n11]),
    Or.inl (by simp [adjListBool, edgesU1G4n11]),
    Or.inl (by simp [adjListBool, edgesU1G4n11]),
    Or.inl (by simp [adjListBool, edgesU1G4n11])⟩

theorem uLamG4n11Fam_girth4 (m : ℕ) :
    TriangleFree (uLamG4n11Fam m) ∧
    (uLamG4n11Fam m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (uLamG4n11Fam m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (uLamG4n11Fam m).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ ∧
    (uLamG4n11Fam m).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ :=
  ⟨fam_triangleFree_aux 11 edgesULamG4n11 hirr_ULamG4n11 (by decide) m,
    Or.inl (by simp [adjListBool, edgesULamG4n11]),
    Or.inl (by simp [adjListBool, edgesULamG4n11]),
    Or.inl (by simp [adjListBool, edgesULamG4n11]),
    Or.inl (by simp [adjListBool, edgesULamG4n11])⟩

/-- Family #2 contains the triangle `0-1-2-0` (exact girth `3`). -/
theorem u1G3Fam_has_triangle (m : ℕ) :
    (u1G3Fam m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (u1G3Fam m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (u1G3Fam m).Adj ⟨2, by omega⟩ ⟨0, by omega⟩ :=
  ⟨Or.inl (by simp [adjListBool, edgesU1G3]),
   Or.inl (by simp [adjListBool, edgesU1G3]),
   Or.inl (by simp [adjListBool, edgesU1G3])⟩

theorem uLamG3Fam_has_triangle (m : ℕ) :
    (uLamG3Fam m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    (uLamG3Fam m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ ∧
    (uLamG3Fam m).Adj ⟨2, by omega⟩ ⟨0, by omega⟩ :=
  ⟨Or.inl (by simp [adjListBool, edgesULamG3]),
   Or.inl (by simp [adjListBool, edgesULamG3]),
   Or.inl (by simp [adjListBool, edgesULamG3])⟩

/-! ### Closed-Form Base Evaluations via Edge-List Bijection -/

private lemma base_deg_eq_aux (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false) (u : Fin (n0 + 3 * 0)) :
    (buildUniGraph n0 base hirr 0).degree u =
      (Finset.univ.filter fun v : Fin n0 =>
        adjListBool n0 base ⟨u.val, by omega⟩ v = true).card := by
  have hlt : u.val < n0 := by have := u.isLt; omega
  rw [buildUniGraph_deg_eq n0 hn0 base hirr 0 u]
  rw [dite_eq_left hlt, ite_eq_right (by omega), add_zero]

private lemma varEUSIndex_base_of_edgelist (n0 : ℕ) (hn0 : 1 ≤ n0) (base : List (ℕ × ℕ))
    (hirr : ∀ u : Fin n0, adjListBool n0 base u u = false)
    (d : Fin n0 → ℕ)
    (hd : ∀ u : Fin n0,
      (Finset.univ.filter fun v : Fin n0 => adjListBool n0 base u v = true).card = d u)
    (hvalid : base.Forall fun e => e.1 < n0 ∧ e.2 < n0 ∧ e.1 ≠ e.2)
    (hnodup : (base.map fun e : ℕ × ℕ =>
      (s(e.1, e.2) : Sym2 ℕ)).Nodup)
    (lam : ℝ) :
    varEUSIndex (buildUniGraph n0 base hirr 0) lam =
      (base.map fun e : ℕ × ℕ =>
        if h : e.1 < n0 ∧ e.2 < n0 then eusEdgeWeight lam (d ⟨e.1, h.1⟩) (d ⟨e.2, h.2⟩)
        else 0).sum := by
  classical
  let G := buildUniGraph n0 base hirr 0
  have hdegG : ∀ u : Fin (n0 + 3 * 0), G.degree u = d ⟨u.val, by omega⟩ := fun u => by
    rw [base_deg_eq_aux n0 hn0 base hirr u, hd]
  let mkEdge : ℕ × ℕ → Sym2 (Fin (n0 + 3 * 0)) := fun e =>
    s(⟨e.1 % (n0 + 3 * 0), Nat.mod_lt _ (by omega)⟩,
      ⟨e.2 % (n0 + 3 * 0), Nat.mod_lt _ (by omega)⟩)
  have hlist_edges : G.edgeFinset = (base.map mkEdge).toFinset := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [mem_edgeFinset, SimpleGraph.mem_edgeSet, List.mem_toFinset, List.mem_map]
    constructor
    · intro huv
      have hb : adjListBool n0 base ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = true := by
        rcases huv with h | ht
        · rw [dite_eq_left ⟨by omega, by omega⟩] at h; exact h
        · rcases ht with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> omega
      unfold adjListBool at hb
      rw [List.any_eq_true] at hb
      obtain ⟨p, hp_mem, hp_eq⟩ := hb
      refine ⟨p, hp_mem, ?_⟩
      have hpv := List.forall_iff_forall_mem.mp hvalid p hp_mem
      have hm1 : p.1 % n0 = p.1 := Nat.mod_eq_of_lt hpv.1
      have hm2 : p.2 % n0 = p.2 := Nat.mod_eq_of_lt hpv.2.1
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp_eq
      dsimp only [mkEdge]
      rcases hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp; rw [hm1]; exact h1),
          Fin.ext (by dsimp; rw [hm2]; exact h2)⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by dsimp; rw [hm1]; exact h1),
          Fin.ext (by dsimp; rw [hm2]; exact h2)⟩)
    · rintro ⟨p, hp_mem, hpe⟩
      have hpv := List.forall_iff_forall_mem.mp hvalid p hp_mem
      have hm1 : p.1 % n0 = p.1 := Nat.mod_eq_of_lt hpv.1
      have hm2 : p.2 % n0 = p.2 := Nat.mod_eq_of_lt hpv.2.1
      have hpa : adjListBool n0 base ⟨p.1, hpv.1⟩ ⟨p.2, hpv.2.1⟩ = true := by
        unfold adjListBool; rw [List.any_eq_true]
        exact ⟨p, hp_mem, by simp⟩
      rcases Sym2.eq_iff.mp hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [dite_eq_left ⟨by omega, by omega⟩]
        have eu : (⟨u.val, by omega⟩ : Fin n0) = ⟨p.1, hpv.1⟩ :=
          Fin.ext (by
            have := congr_arg Fin.val h1; dsimp [mkEdge] at this
            rw [hm1] at this; exact this.symm)
        have ev : (⟨v.val, by omega⟩ : Fin n0) = ⟨p.2, hpv.2.1⟩ :=
          Fin.ext (by
            have := congr_arg Fin.val h2; dsimp [mkEdge] at this
            rw [hm2] at this; exact this.symm)
        rw [eu, ev]; exact hpa
      · left; rw [dite_eq_left ⟨by omega, by omega⟩]
        have eu : (⟨u.val, by omega⟩ : Fin n0) = ⟨p.2, hpv.2.1⟩ :=
          Fin.ext (by
            have := congr_arg Fin.val h2; dsimp [mkEdge] at this
            rw [hm2] at this; exact this.symm)
        have ev : (⟨v.val, by omega⟩ : Fin n0) = ⟨p.1, hpv.1⟩ :=
          Fin.ext (by
            have := congr_arg Fin.val h1; dsimp [mkEdge] at this
            rw [hm1] at this; exact this.symm)
        rw [eu, ev]; unfold adjListBool; rw [List.any_eq_true]
        exact ⟨p, hp_mem, by simp⟩
  have hmk_nodup : (base.map mkEdge).Nodup := by
    have hinj : ∀ a ∈ base, ∀ b ∈ base, mkEdge a = mkEdge b →
        (s(a.1, a.2) : Sym2 ℕ) = s(b.1, b.2) := by
      intro a ha b hb heq
      have hav := List.forall_iff_forall_mem.mp hvalid a ha
      have hbv := List.forall_iff_forall_mem.mp hvalid b hb
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := congr_arg Fin.val h1; have e2 := congr_arg Fin.val h2
        dsimp [mkEdge] at e1 e2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1 e2
        exact Sym2.eq_iff.mpr (Or.inl ⟨e1, e2⟩)
      · have e1 := congr_arg Fin.val h1; have e2 := congr_arg Fin.val h2
        dsimp [mkEdge] at e1 e2
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1 e2
        exact Sym2.eq_iff.mpr (Or.inr ⟨e1, e2⟩)
    rw [List.nodup_iff_injective_get] at hnodup ⊢
    intro i j hij
    have hi : i.val < base.length := by simpa using i.isLt
    have hj : j.val < base.length := by simpa using j.isLt
    have hmap : mkEdge (base.get ⟨i.val, hi⟩) = mkEdge (base.get ⟨j.val, hj⟩) := by
      simpa using hij
    have heq := hinj _ (List.get_mem base ⟨i.val, hi⟩) _
      (List.get_mem base ⟨j.val, hj⟩) hmap
    have hidx : (⟨i.val, by simpa using hi⟩ :
          Fin (base.map fun e : ℕ × ℕ => (s(e.1, e.2) : Sym2 ℕ)).length) =
        ⟨j.val, by simpa using hj⟩ :=
      hnodup (by simpa using heq)
    exact Fin.ext (by simpa using congr_arg Fin.val hidx)
  unfold varEUSIndex
  rw [hlist_edges, List.sum_toFinset _ hmk_nodup, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpv := List.forall_iff_forall_mem.mp hvalid p hp
  have hcond : p.1 < n0 ∧ p.2 < n0 := ⟨hpv.1, hpv.2.1⟩
  dsimp only [Function.comp_apply, mkEdge]
  rw [Sym2.lift_mk, dite_eq_left hcond]
  have d1 : (buildUniGraph n0 base hirr 0).degree
      ⟨p.1 % (n0 + 3 * 0), Nat.mod_lt _ (by omega)⟩ = d ⟨p.1, hpv.1⟩ := by
    rw [hdegG]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have d2 : (buildUniGraph n0 base hirr 0).degree
      ⟨p.2 % (n0 + 3 * 0), Nat.mod_lt _ (by omega)⟩ = d ⟨p.2, hpv.2.1⟩ := by
    rw [hdegG]; congr 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  exact congr_arg₂ (eusEdgeWeight lam) d1 d2

/-- Exact index difference for Family #1 (`g = 4`, `n = 12 + 3*m`), independent of `m`. -/
theorem varEUSIndex_g4Fam_diff (m : ℕ) (lam : ℝ) :
    varEUSIndex (uLamG4Fam m) lam - varEUSIndex (u1G4Fam m) lam = deltaG4 lam := by
  unfold uLamG4Fam u1G4Fam
  rw [buildUniGraph_index_eq 12 (by omega) edgesULamG4 hirr_ULamG4 m (by decide) (by decide) lam,
    buildUniGraph_index_eq 12 (by omega) edgesU1G4 hirr_U1G4 m (by decide) (by decide) lam]
  have h1 := varEUSIndex_base_of_edgelist 12 (by omega) edgesULamG4 hirr_ULamG4
    (fun u => match u.val with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 4 | _ => 1)
    (by decide) (by decide) (by decide) lam
  have h2 := varEUSIndex_base_of_edgelist 12 (by omega) edgesU1G4 hirr_U1G4
    (fun u => match u.val with | 0 => 4 | 1 => 4 | 2 => 4 | 3 => 4 | _ => 1)
    (by decide) (by decide) (by decide) lam
  rw [h1, h2]
  simp [edgesULamG4, edgesU1G4, deltaG4, eusEdgeWeight_comm lam 4 2,
    eusEdgeWeight_comm lam 4 1]
  ring

/-- Exact index difference for Family #2 (`g = 3`, `n = 11 + 3*m`), independent of `m`. -/
theorem varEUSIndex_g3Fam_diff (m : ℕ) (lam : ℝ) :
    varEUSIndex (uLamG3Fam m) lam - varEUSIndex (u1G3Fam m) lam = deltaG3 lam := by
  unfold uLamG3Fam u1G3Fam
  rw [buildUniGraph_index_eq 11 (by omega) edgesULamG3 hirr_ULamG3 m (by decide) (by decide) lam,
    buildUniGraph_index_eq 11 (by omega) edgesU1G3 hirr_U1G3 m (by decide) (by decide) lam]
  have h1 := varEUSIndex_base_of_edgelist 11 (by omega) edgesULamG3 hirr_ULamG3
    (fun u => match u.val with | 0 => 4 | 1 => 4 | 2 => 2 | 3 => 2 | 4 => 4 | _ => 1)
    (by decide) (by decide) (by decide) lam
  have h2 := varEUSIndex_base_of_edgelist 11 (by omega) edgesU1G3 hirr_U1G3
    (fun u => match u.val with | 0 => 4 | 1 => 4 | 2 => 3 | 3 => 4 | _ => 1)
    (by decide) (by decide) (by decide) lam
  rw [h1, h2]
  simp [edgesULamG3, edgesU1G3, deltaG3, eusEdgeWeight_comm lam 4 2,
    eusEdgeWeight_comm lam 4 3, eusEdgeWeight_comm lam 4 1]
  ring

/-- Exact index difference for Family #3 (`g = 4`, `n = 11 + 3*m`), independent of `m`. -/
theorem varEUSIndex_g4n11Fam_diff (m : ℕ) (lam : ℝ) :
    varEUSIndex (uLamG4n11Fam m) lam - varEUSIndex (u1G4n11Fam m) lam = deltaG4n11 lam := by
  unfold uLamG4n11Fam u1G4n11Fam
  rw [buildUniGraph_index_eq 11 (by omega) edgesULamG4n11 hirr_ULamG4n11 m
      (by decide) (by decide) lam,
    buildUniGraph_index_eq 11 (by omega) edgesU1G4n11 hirr_U1G4n11 m
      (by decide) (by decide) lam]
  have h1 := varEUSIndex_base_of_edgelist 11 (by omega) edgesULamG4n11 hirr_ULamG4n11
    (fun u => match u.val with | 0 => 4 | 1 => 2 | 2 => 4 | 3 => 2 | 4 => 4 | _ => 1)
    (by decide) (by decide) (by decide) lam
  have h2 := varEUSIndex_base_of_edgelist 11 (by omega) edgesU1G4n11 hirr_U1G4n11
    (fun u => match u.val with | 0 => 4 | 1 => 4 | 2 => 4 | 3 => 3 | _ => 1)
    (by decide) (by decide) (by decide) lam
  rw [h1, h2]
  simp [edgesULamG4n11, edgesU1G4n11, deltaG4n11, eusEdgeWeight_comm lam 4 2,
    eusEdgeWeight_comm lam 4 3, eusEdgeWeight_comm lam 4 1, eusEdgeWeight_comm lam 3 1]
  ring

/-- **Main Theorem 1 (Family #1, `g = 4`, `n = 12 + 3*m`)**: exact phase transition at
    `lambdaCritG4 = (-85 + 8 * Real.sqrt 22) / 28` for every `m : ℕ` and `lam > -2`. -/
theorem unicyclic_g4Fam_exact_phase_transition (m : ℕ) {lam : ℝ} (hlam : -2 < lam) :
    (varEUSIndex (u1G4Fam m) lam < varEUSIndex (uLamG4Fam m) lam ↔ lam < lambdaCritG4) ∧
    (varEUSIndex (uLamG4Fam m) lam = varEUSIndex (u1G4Fam m) lam ↔ lam = lambdaCritG4) ∧
    (varEUSIndex (uLamG4Fam m) lam < varEUSIndex (u1G4Fam m) lam ↔ lambdaCritG4 < lam) := by
  have hd := varEUSIndex_g4Fam_diff m lam
  have hs := deltaG4_sign_iff hlam
  exact ⟨by rw [← sub_pos, hd]; exact hs.1,
    by rw [← sub_eq_zero, hd]; exact hs.2.1,
    by rw [← sub_neg, hd]; exact hs.2.2⟩

/-- **Main Theorem 2 (Family #2, `g = 3`, `n = 11 + 3*m`)**: exact phase transition at
    `lambdaCritG3 = (-66 + 6 * Real.sqrt 29) / 23` for every `m : ℕ` and `lam > -2`. -/
theorem unicyclic_g3Fam_exact_phase_transition (m : ℕ) {lam : ℝ} (hlam : -2 < lam) :
    (varEUSIndex (u1G3Fam m) lam < varEUSIndex (uLamG3Fam m) lam ↔ lam < lambdaCritG3) ∧
    (varEUSIndex (uLamG3Fam m) lam = varEUSIndex (u1G3Fam m) lam ↔ lam = lambdaCritG3) ∧
    (varEUSIndex (uLamG3Fam m) lam < varEUSIndex (u1G3Fam m) lam ↔ lambdaCritG3 < lam) := by
  have hd := varEUSIndex_g3Fam_diff m lam
  have hs := deltaG3_sign_iff hlam
  exact ⟨by rw [← sub_pos, hd]; exact hs.1,
    by rw [← sub_eq_zero, hd]; exact hs.2.1,
    by rw [← sub_neg, hd]; exact hs.2.2⟩

/-- **Main Theorem 3 (Family #3, `g = 4`, `n = 11 + 3*m`)**: strict phase-transition flip
    bracket inside `(-10004/10000, -10003/10000)`, strictly below `-1`, for every `m : ℕ`. -/
theorem unicyclic_g4n11Fam_flip_bracket (m : ℕ) :
    varEUSIndex (u1G4n11Fam m) (-10004 / 10000) <
      varEUSIndex (uLamG4n11Fam m) (-10004 / 10000) ∧
    varEUSIndex (uLamG4n11Fam m) (-10003 / 10000) <
      varEUSIndex (u1G4n11Fam m) (-10003 / 10000) ∧
    varEUSIndex (uLamG4n11Fam m) (-1) < varEUSIndex (u1G4n11Fam m) (-1) := by
  have hb := deltaG4n11_flip_bracket
  refine ⟨?_, ?_, ?_⟩
  · have := varEUSIndex_g4n11Fam_diff m (-10004 / 10000); linarith
  · have := varEUSIndex_g4n11Fam_diff m (-10003 / 10000); linarith
  · have := varEUSIndex_g4n11Fam_diff m (-1); linarith

/-- **Main Theorem 4 (Positive Half-Line Stability)**: for every `m : ℕ` and `lam ≥ 0`,
    all three classical-regime chemical unicyclic graphs strictly beat their negative-`λ`
    competitors (including Sombor `lam = 0` and Euler–Sombor `lam = 1`). -/
theorem unicyclic_all_three_stable_on_nonneg (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    varEUSIndex (uLamG4Fam m) lam < varEUSIndex (u1G4Fam m) lam ∧
    varEUSIndex (uLamG3Fam m) lam < varEUSIndex (u1G3Fam m) lam ∧
    varEUSIndex (uLamG4n11Fam m) lam < varEUSIndex (u1G4n11Fam m) lam := by
  have hs := eus_unicyclic_swaps_neg_on_nonneg hlam
  refine ⟨?_, ?_, ?_⟩
  · have := varEUSIndex_g4Fam_diff m lam; linarith
  · have := varEUSIndex_g3Fam_diff m lam; linarith
  · have := varEUSIndex_g4n11Fam_diff m lam; linarith

end UnicyclicEUSFlip

end
