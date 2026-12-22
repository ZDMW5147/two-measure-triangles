module

public import MixCases0
public import MixCases1
public import MixCases2
public import SixBound

/-
The diagonal and distinct-pair inequalities, including an explicit Boolean matrix version.
-/

@[expose] public section
set_option autoImplicit false

namespace Moments.Sharp.Table
open Arc Fifth
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000

theorem sizes : small plan = true := by decide +kernel

theorem checkedAll : Sound plan ∧ NegativePlan plan := by
  apply complete (g := guide) (u := reply) sizes
  · rintro ⟨p,q,a⟩
    cases p <;> cases q <;> cases a
    · exact old0
    · exact old1
    · exact old2
    · exact old3
    · exact old4
    · exact old5
    · exact old6
    · exact old7
    · exact old8
    · exact old9
    · exact old10
    · exact old11
  · rintro ⟨p,q,a⟩
    cases p <;> cases q <;> cases a
    · exact tests0
    · exact tests1
    · exact tests2
    · exact tests3
    · exact tests4
    · exact tests5
    · exact tests6
    · exact tests7
    · exact tests8
    · exact tests9
    · exact tests10
    · exact tests11

theorem exclusion : Exclusion prior (671/250) := by
  have h : Exclusion prior (target plan.q) := validated checkedAll.1 checkedAll.2
  change Exclusion prior ((26840:ℝ) / 10000) at h
  rw [show (671:ℝ)/250 = 26840/10000 by norm_num]
  exact @h


end Moments.Sharp.Table

noncomputable section
open Finset
namespace Moments.Sharp

variable {V : Type} [Fintype V] {G : Graph V} {w : Weights V}

theorem sparse (o : Oriented G) (nt : ¬Triangle G) : Sparse G prior := by
  intro w hw h
  obtain ⟨i,hi⟩ := h
  by_cases b : ∃ j, i ≠ j ∧ 0 < w j
  · obtain ⟨j,hj,pos⟩ := b
    obtain ⟨k,pk,dk⟩ := Six.strict_weighted_bound o nt hw ⟨i,j,hj,hi,pos⟩
    exact ⟨k,pk,dk.le.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ pk.le) (by norm_num))⟩
  refine ⟨i,hi,?_⟩
  have e : step G w i = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases a : i = j
    · subst j
      simp [o.loopless i]
    · have z : w j = 0 := le_antisymm (not_lt.mp fun h => b ⟨j,a,h⟩) (hw j)
      simp [z]
  rw [e]
  exact mul_nonneg (by norm_num [prior]) (sum_nonneg fun j _ => hw j)

variable [Nonempty V] {d : ℝ}
theorem strict (o : Oriented G) (nt : ¬ Triangle G)
    (hw : 0 ≤ w) (hd : 0 < d) (h : ∀ i, d ≤ step G w i) :
    671/250 * d^2 < energy G w := by
  have norm (i) : 1 ≤ step G (fun j => d⁻¹ * w j) i := by
    rw [step_scale,inv_mul_eq_div]
    exact (one_le_div hd).mpr (h i)
  have lim := Table.exclusion.minimum (Fintype.card V) le_rfl o nt (sparse o nt)
    (sparse o.reverse (mt Triangle.reverse nt))
    (y := fun j => d⁻¹ * w j) ⟨fun i => mul_nonneg (inv_nonneg.mpr hd.le) (hw i),norm⟩
  rw [Weighted.rescale,inv_pow,inv_mul_eq_div] at lim
  exact (lt_div_iff₀ (sq_pos_of_pos hd)).mp lim

theorem bound (o : Oriented G) (nt : ¬ Triangle G)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (h : ∀ i, d ≤ step G w i) :
    671/250 * d^2 ≤ energy G w := by
  rcases hd.eq_or_lt with e|a
  · rw [← e]
    simpa [energy] using pair_nonneg hw (step_nonneg (blank G) hw)
  · exact (strict o nt hw a h).le

theorem distinct (o : Oriented G) (nt : ¬ Triangle G)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (h : ∀ i, d ≤ step G w i) :
    671/250 * d^2 ≤ missing G w := by
  by_contra! bad
  let gap := 671/250 * d^2 - missing G w
  have hg : 0 < gap := sub_pos.mpr bad
  obtain ⟨k,hk⟩ := exists_nat_gt (pair w w / gap)
  let m := k+1
  have hm : (0:ℝ) < m := by unfold m; positivity
  have hm' : pair w w < (m:ℝ) * gap := by
    apply (div_lt_iff₀ hg).mp
    exact hk.trans (by unfold m; push_cast; linarith)
  have e : 671/250 * ((m:ℝ)*d)^2 ≤ energy (expand G m) (copies w m) := by
    have hm0 : NeZero m := ⟨Nat.succ_ne_zero _⟩
    exact bound (o.expand m) (expand_free o nt m) (fun i => hw i.1)
      (mul_nonneg hm.le hd) (fun i =>
        (mul_le_mul_of_nonneg_left (h _) hm.le).trans (expand_degree hw G i))
  rw [expand_energy o] at e
  have f := mul_lt_mul_of_pos_left hm' hm
  unfold gap at f
  linarith only [e,f]
end Moments.Sharp
end

open Finset
namespace DirectSharp

/-- Boolean matrices and explicit sums, with explicit conditions on entries. -/
theorem direct (n : ℕ) (hn : 0 < n) (A : Fin n → Fin n → Bool)
    (one : ∀ i j, A i j = true → A j i = false)
    (three : ∀ i j k, A i j = true → A j k = true → A k i = false)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (d : ℝ) (hd : 0 ≤ d)
    (rows : ∀ i, d ≤ ∑ j, if A i j then x j else (0 : ℝ)) :
    671 * d^2 ≤ 250 * ∑ i, ∑ j,
      if i ≠ j ∧ A i j = false ∧ A j i = false then x i * x j else (0 : ℝ) := by
  let G := fun i j => A i j = true
  have nv : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have o : Moments.Oriented G := by
    constructor
    intro i j a b
    have f := one i j a
    change A j i = true at b
    rw [b] at f
    contradiction
  have t : ¬Moments.Triangle G := by
    rintro ⟨i,j,k,e,f,a⟩
    have h := three i j k e f
    change A k i = true at a
    rw [a] at h
    contradiction
  have r (i) : d ≤ Moments.step G x i := by
    simpa [Moments.step,Moments.bit,G,ite_mul] using rows i
  have e := Moments.Sharp.distinct o t (w := x) hx hd r
  have formula : Moments.missing G x = ∑ i, ∑ j,
      if i ≠ j ∧ A i j = false ∧ A j i = false then x i * x j else (0 : ℝ) := by
    unfold Moments.missing Moments.pair Moments.step
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases a : i = j <;> cases h : A i j <;> cases h' : A j i <;>
      simp [Moments.bit,Moments.holes,Moments.blank,G,a,h,h']
  rw [formula] at e
  linarith

end DirectSharp

end

#print axioms Moments.Sharp.Table.exclusion
#print axioms Moments.Sharp.sparse
#print axioms Moments.Sharp.strict
#print axioms Moments.Sharp.bound
#print axioms Moments.Sharp.distinct
#print axioms DirectSharp.direct
