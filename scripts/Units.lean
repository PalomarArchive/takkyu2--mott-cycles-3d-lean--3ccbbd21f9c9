module

import Solution

/-!
# Downstream physical-unit and cycle-sum check

This standalone consumer script imports only `Solution` and checks:
1. the expanded labelled-trace and distinct-cycle sum formula for `Mott.P₂`, and
2. conversion of `Mott.separation3D` from dimensionless units (`U = 1`) to any
   positive physical on-site repulsion `U > 0`, including two-sided twist
   differentiability of the physical free energy and scaling of the equilibrium
   stiffness by `U`.

This file is never imported by `Challenge.lean` or `Solution.lean`.
-/

open Finset Matrix NormedSpace Filter Mott
noncomputable section

namespace UnitsCheck

theorem expanded_pair_formula (L : ℕ) (r B : ℝ) :
    P₂ L r B =
      ∑ σ : Equiv.Perm (Fin (L ^ 3)),
        ((∑ X : Named L, (exp (-B • (diagonal (fun Y : Named L => potential (occupation Y)) -
          r • ∑ e : Edge L, move (L ^ 3) (src e) (dst e))) : Matrix (Named L) (Named L) ℝ) X (X ∘ σ)) /
          (Nat.factorial (L ^ 3) * trace (exp (-B • (diagonal potential -
            r • ∑ e : Edge L, boson (L ^ 3) (src e) (dst e)))))) *
        ((∑ C ∈ univ.image (orbit σ), (C.card : ℝ) * (C.card - (1 : ℝ))) /
          (((L ^ 3 : ℕ) : ℝ) * (((L ^ 3 : ℕ) : ℝ) - 1))) := by
  unfold P₂ average
  exact sum_congr rfl fun σ _ => congrArg (prob L r B σ * ·) (pair_by_cycles σ)

theorem physical_units_separation :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ U : ℝ, 0 < U →
        let t := U * r
        let β := s / (2 * U * r ^ 2)
        0 < β ∧ t / U = r ∧ 2 * β * t ^ 2 / U = s ∧
        (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
          0 < trace (exp (-β • (U • H L r))) ∧
          (∀ x y : Site L,
            |trace (exp (-β • (U • H L r)) * boson (L ^ 3) y x) /
              trace (exp (-β • (U • H L r)))| ≤ C * Real.exp (-c * separation x y)) ∧
          (∀ i : Axis,
            let F := fun φ => -Real.log (trace (exp (-β • (U • twistedH L r i φ)))).re / β
            let Wsq := ∑' n, ∑ h : History L n, mass r (β * U) h * (winding h.2.2 i : ℝ) ^ 2
            HasDerivAt F 0 0 ∧ HasDerivAt (deriv F) (Wsq / β) 0 ∧
            0 ≤ (L : ℝ) ^ 2 * Wsq / (β * (L : ℝ) ^ 3) ∧
            (L : ℝ) ^ 2 * Wsq / (β * (L : ℝ) ^ 3) ≤ C * Real.exp (-c * L))) ∧
        0 < liminf (fun L : ℕ => P₂ L r (β * U)) atTop := by
  obtain ⟨s₀, hs₀, ht⟩ := Mott.separation3D
  refine ⟨s₀, hs₀, fun s hs => ?_⟩
  obtain ⟨r₀, hr₀, h⟩ := ht s hs
  refine ⟨r₀, hr₀, fun r hr hmax U hU => ?_⟩
  let β := s / (2 * U * r ^ 2)
  have hs' := lt_of_lt_of_le hs₀ hs
  have hb : 0 < β := by unfold β; positivity
  have scale : β * U = beta s r := by unfold β beta; field_simp
  have hh := h r hr hmax
  rw [← scale] at hh
  obtain ⟨hB, ⟨C, c, hC, hc, hl⟩, hp⟩ := hh
  refine ⟨hb, by field_simp, by field_simp, ?_, hp⟩
  refine ⟨max 1 U * C, c, by positivity, hc, fun L hL => ?_⟩
  obtain ⟨hz, hg, hy⟩ := hl L hL
  have eH : -β • (U • H L r) = -(β * U) • H L r := by rw [smul_smul, neg_mul]
  rw [eH]
  refine ⟨hz, fun x y => (hg x y).trans ?_, fun i => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC.le (le_max_left _ _))
      (Real.exp_pos _).le
  · have eF : (fun φ => -Real.log (trace (exp (-β • (U • twistedH L r i φ)))).re / β) =
        fun φ => U * freeEnergy L r (β * U) i φ := by
      funext φ
      unfold freeEnergy twistedZ
      rw [smul_smul, neg_mul]
      field_simp
    obtain ⟨_, _, _, d, dd, _, _⟩ := equilibrium_response L hL r (β * U) hr.le hB i
    have eD : W₂ L r (β * U) i / β = U * (W₂ L r (β * U) i / (β * U)) := by field_simp
    have eY : (L : ℝ) ^ 2 * W₂ L r (β * U) i / (β * (L : ℝ) ^ 3) =
        U * stiffness L r (β * U) i := by unfold stiffness; field_simp
    dsimp only
    rw [eF, deriv_const_mul_field']
    change _ ∧ HasDerivAt _ (W₂ L r (β * U) i / β) 0 ∧
      0 ≤ (L : ℝ) ^ 2 * W₂ L r (β * U) i / (β * (L : ℝ) ^ 3) ∧
      (L : ℝ) ^ 2 * W₂ L r (β * U) i / (β * (L : ℝ) ^ 3) ≤ _
    rw [eD, eY]
    refine ⟨by simpa only [mul_zero] using d.const_mul U, dd.const_mul U,
      mul_nonneg hU.le (hy i).1, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul (le_max_right _ _) (hy i).2.1 (hy i).1 (le_trans hU.le (le_max_right _ _))

set_option pp.fullNames true

#print axioms expanded_pair_formula
#print axioms physical_units_separation

end UnitsCheck
