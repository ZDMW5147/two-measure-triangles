import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-
Capacities of side and diagonal relations of four-cycles.
The main comparison is Opposite.diagonal_comparison near the end.
-/

/- OptBase -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


/-- Mass on a finite set. -/
def mass (x : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, x v

def Mon (g : Finset V → ℝ) : Prop := ∀ ⦃S T⦄, S ⊆ T → g S ≤ g T

def Sub (g : Finset V → ℝ) : Prop := ∀ S T, g (S ∪ T) + g (S ∩ T) ≤ g S + g T

/-- A witness that a coordinate may be charged at rate r. -/
def Witness (g : Finset V → ℝ) (x : V → ℝ) (E : Finset V) (i : V) (r : ℝ) : Prop :=
  ∃ S ⊆ E, i ∈ S ∧ ∀ T ⊆ S, g S - g T ≤ r * mass x (S \ T)

variable {x : V → ℝ} {S T E : Finset V} {g : Finset V → ℝ} {r : ℝ}
omit [Fintype V] in
theorem mass_nn (hx : ∀ v, 0 ≤ x v) (S : Finset V) : 0 ≤ mass x S :=
  sum_nonneg fun i _ => hx i

omit [Fintype V] in
theorem mass_pos (hx : ∀ v, 0 < x v) (h : S.Nonempty) : 0 < mass x S :=
  sum_pos (fun i _ => hx i) h

omit [Fintype V] in
theorem mass_sub (x : V → ℝ) (h : S ⊆ T) : mass x (T \ S) = mass x T - mass x S :=
  sum_sdiff_eq_sub h

omit [Fintype V] in
theorem mass_mono (hx : ∀ v, 0 ≤ x v) (h : S ⊆ T) : mass x S ≤ mass x T :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hx i

omit [Fintype V] in
theorem mass_union (x : V → ℝ) (h : Disjoint S T) :
    mass x (S ∪ T) = mass x S + mass x T := sum_union h

omit [Fintype V] in
theorem minimum_ratio (hx : ∀ v, 0 < x v) (hg : g ∅ = 0) (hm : Mon g)
    (he : E.Nonempty) :
    ∃ S ⊆ E, S.Nonempty ∧ ∃ r : ℝ, 0 ≤ r ∧ g S = r * mass x S ∧
      ∀ T ⊆ E, r * mass x T ≤ g T := by
  let F := E.powerset.filter (fun T => T.Nonempty)
  have hF : F.Nonempty := ⟨E, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), he⟩⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image F (fun S => g S / mass x S) hF
  obtain ⟨a, b⟩ := mem_filter.mp hs
  have hn : 0 < mass x S := mass_pos hx b
  refine ⟨S, mem_powerset.mp a,b,g S / mass x S, ?_, ?_, ?_⟩
  · exact div_nonneg (hg ▸ hm (empty_subset S) : 0 ≤ g S) hn.le
  · exact (div_mul_cancel₀ (g S) hn.ne').symm
  · intro T hT
    by_cases ht : T.Nonempty
    · exact (le_div_iff₀ (mass_pos hx ht)).mp
        (hmin T (mem_filter.mpr ⟨mem_powerset.mpr hT, ht⟩))
    · rw [not_nonempty_iff_eq_empty.mp ht]
      simp [mass, hg]

omit [Fintype V] in
theorem contracted (S : Finset V) (hm : Mon g) (hs : Sub g) :
    Mon (fun T => g (S ∪ T) - g S) ∧ Sub (fun T => g (S ∪ T) - g S) := by
  refine ⟨?_,?_⟩
  · intro P Q h
    exact sub_le_sub (hm (union_subset_union (Subset.refl _) h)) (le_refl _)
  intro P Q
  have h := hs (S ∪ P) (S ∪ Q)
  have e : (S ∪ P) ∪ (S ∪ Q) = S ∪ (P ∪ Q) := by ext; simp; tauto
  have e' : (S ∪ P) ∩ (S ∪ Q) = S ∪ (P ∩ Q) := by ext; simp; tauto
  rw [e,e'] at h
  dsimp
  linarith

omit [Fintype V] in
theorem merge_loss (hs : Sub g) (hS : Disjoint S T)
    (h1 : ∀ P ⊆ S, g S - g P ≤ r * mass x (S \ P))
    (h2 : ∀ Q ⊆ T, g (S ∪ T) - g (S ∪ Q) ≤ r * mass x (T \ Q)) :
    ∀ W ⊆ S ∪ T, g (S ∪ T) - g W ≤ r * mass x ((S ∪ T) \ W) := by
  intro W hW
  have h := hs S W
  have ew : S ∪ W = S ∪ (T ∩ W) := by
    ext z
    simp only [mem_union,mem_inter]
    have hw : z ∈ W → z ∈ S ∨ z ∈ T := fun hz => mem_union.mp (hW hz)
    tauto
  rw [ew] at h
  have a := h1 (S ∩ W) (inter_subset_left)
  have b := h2 (T ∩ W) inter_subset_left
  have d : Disjoint (S \ (S ∩ W)) (T \ (T ∩ W)) :=
    hS.mono sdiff_subset sdiff_subset
  have e : (S ∪ T) \ W = S \ (S ∩ W) ∪ T \ (T ∩ W) := by
    ext; simp; tauto
  rw [e,mass_union x d,mul_add]
  linarith

end Opposite
end

/- OptRates -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


omit [Fintype V] in
theorem rates (E : Finset V) {x : V → ℝ} (hx : ∀ v, 0 < x v)
    (g : Finset V → ℝ) (hg : g ∅ = 0) (hm : Mon g) (hs : Sub g) :
    ∃ a : V → ℝ, (∀ i ∈ E, 0 ≤ a i ∧ Witness g x E i (a i)) ∧
      ∑ i ∈ E, x i * a i = g E := by
  induction E using Finset.strongInductionOn generalizing g with
  | _ E ih =>
    by_cases he : E.Nonempty
    · obtain ⟨S, hSE, hn, r, hr, hrg, hmin⟩ := minimum_ratio hx hg hm he
      have loss (P) (hp : P ⊆ S) : g S - g P ≤ r * mass x (S \ P) := by
        rw [mass_sub _ hp,hrg,mul_sub]
        exact sub_le_sub (le_refl _) (hmin P (hp.trans hSE))
      let g' := fun T => g (S ∪ T) - g S
      obtain ⟨mm, ss⟩ := contracted S hm hs
      obtain ⟨a, ha, ha'⟩ := ih _ (sdiff_ssubset hSE hn) g' (by simp [g']) mm ss
      refine ⟨fun i => if i ∈ S then r else a i, ?_, ?_⟩
      · intro i hi
        dsimp only
        by_cases his : i ∈ S
        · rw [ite_eq_left his]
          exact ⟨hr,S,hSE,his,loss⟩
        rw [ite_eq_right his]
        obtain ⟨h0,T,hT,hit,hl⟩ := ha i (mem_sdiff.mpr ⟨hi,his⟩)
        have hD : Disjoint S T :=
          disjoint_left.mpr fun p hp ht => (mem_sdiff.mp (hT ht)).2 hp
        have he' : S ∪ T ⊆ E := union_subset hSE (hT.trans sdiff_subset)
        have hv : r ≤ a i := by
          have z := hl ∅ (empty_subset T)
          simp [g'] at z
          have h := hmin (S ∪ T) he'
          rw [mass_union x hD,mul_add, ← hrg] at h
          exact le_of_mul_le_mul_right (by linarith : r * mass x T ≤ a i * mass x T)
            (mass_pos hx ⟨i,hit⟩)
        refine ⟨h0,S ∪ T,he',mem_union_right _ hit,merge_loss hs hD ?_ ?_⟩
        · exact fun P hp => (loss P hp).trans
            (mul_le_mul_of_nonneg_right hv (mass_nn (fun j => (hx j).le) _))
        · intro Q hQ
          have t := hl Q hQ
          dsimp [g'] at t
          linarith
      · have t := sum_sdiff (f := fun i => x i * if i ∈ S then r else a i) hSE
        rw [← t]
        have b1 : (∑ i ∈ E \ S, x i * if i ∈ S then r else a i) = g' (E \ S) := by
          refine Eq.trans (sum_congr rfl ?_) ha'
          intro i hi
          rw [ite_eq_right (mem_sdiff.mp hi).2]
        have b2 : (∑ i ∈ S, x i * if i ∈ S then r else a i) = g S := by
          rw [hrg,mul_comm,mass,sum_mul]
          exact sum_congr rfl fun i hi => by rw [ite_eq_left hi]
        rw [b1,b2]
        dsimp [g']
        rw [union_comm S,sdiff_union_of_subset hSE,sub_add_cancel]
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨fun _ => 0,by simp,by simp [hg]⟩

/-- Reachable columns of a bipartite relation. -/
def nbr (L : V → V → Prop) (S : Finset V) : Finset V :=
  {u | ∃ i ∈ S, L i u}

theorem mem_nbr {L : V → V → Prop} {S : Finset V} {u : V} :
    u ∈ nbr L S ↔ ∃ i ∈ S, L i u := by simp [nbr]

theorem nbr_mono (L : V → V → Prop) {P Q : Finset V} (h : P ⊆ Q) :
    nbr L P ⊆ nbr L Q := by
  intro u hu
  obtain ⟨v,hv,h⟩ := mem_nbr.mp hu
  exact mem_nbr.mpr ⟨v, ‹P ⊆ Q› hv,h⟩

theorem coverage_rates (L : V → V → Prop) (E : Finset V) {x y : V → ℝ}
    (hx : ∀ v, 0 < x v) (hy : ∀ v, 0 ≤ y v) :
    ∃ a : V → ℝ, (∀ i ∈ E, 0 ≤ a i ∧
      Witness (fun T => mass y (nbr L T)) x E i (a i)) ∧
      ∑ i ∈ E, x i * a i = mass y (nbr L E) := by
  apply rates E hx
  · simp [mass,nbr]
  · exact fun _ _ h => mass_mono hy (nbr_mono L h)
  intro S T
  have hu : nbr L (S ∪ T) = nbr L S ∪ nbr L T := by
    ext z
    simp only [mem_nbr,mem_union]
    constructor
    · rintro ⟨v,hv,h⟩
      exact hv.elim (fun h' => Or.inl ⟨v,h',h⟩) (fun h' => Or.inr ⟨v,h',h⟩)
    · rintro (⟨v,hv,h⟩|⟨v,hv,h⟩)
      · exact ⟨v,Or.inl hv,h⟩
      · exact ⟨v,Or.inr hv,h⟩
  have hi : nbr L (S ∩ T) ⊆ nbr L S ∩ nbr L T :=
    subset_inter (nbr_mono _ inter_subset_left) (nbr_mono _ inter_subset_right)
  dsimp
  rw [hu]
  exact (add_le_add (le_refl _) (mass_mono hy hi)).trans_eq
    (sum_union_inter (f := y))

end Opposite
end

/- OptCross -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {P Q : Finset V} {x y : V → ℝ} {L R : V → V → Prop}

theorem loss_cross (hy : ∀ v, 0 ≤ y v) {a : ℝ}
    (h : ∀ T ⊆ P, mass y (nbr L P) - mass y (nbr L T) ≤ a * mass x (P \ T))
    (hc : ∀ i ∈ P, ∀ j ∈ Q, L i j ↔ R j i) :
    mass y (Q ∩ nbr L P) ≤ a * mass x (P ∩ nbr R Q) := by
  have sub : Q ∩ nbr L P ⊆ nbr L P \ nbr L (P \ nbr R Q) := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_inter.mp hj
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro hn
    obtain ⟨i, hi,hij⟩ := mem_nbr.mp hn
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact hn (mem_nbr.mpr ⟨j,hj,(hc i hi j hj).mp hij⟩)
  have z := mass_mono hy sub
  rw [mass_sub _ (nbr_mono _ sdiff_subset)] at z
  have e : P \ (P \ nbr R Q) = P ∩ nbr R Q := by ext; simp
  have v := h _ (sdiff_subset (t := nbr R Q))
  rw [e] at v
  exact z.trans v

theorem cross_bound (hx : ∀ v, 0 < x v) (hy : ∀ v, 0 < y v)
    {E F : Finset V} {i j : V} {a b : ℝ} (ha : 0 ≤ a)
    (hw : Witness (fun T => mass y (nbr L T)) x E i a)
    (hz : Witness (fun T => mass x (nbr R T)) y F j b)
    (hc : ∀ u ∈ E, ∀ v ∈ F, L u v ↔ R v u) (he : L i j) : 1 ≤ a * b := by
  obtain ⟨S,hS,hi,h⟩ := hw
  obtain ⟨T,hT,hj,k⟩ := hz
  have e : ∀ u ∈ S, ∀ v ∈ T, L u v ↔ R v u :=
    fun u hu v hv => hc u (hS hu) v (hT hv)
  have r := loss_cross (fun i => (hy i).le) h e
  have s := loss_cross (fun i => (hx i).le) k (fun v hv u hu => (e u hu v hv).symm)
  have t : 0 < mass y (T ∩ nbr L S) :=
    mass_pos hy ⟨j,mem_inter.mpr ⟨hj,mem_nbr.mpr ⟨i,hi,he⟩⟩⟩
  apply le_of_mul_le_mul_right _ t
  rw [one_mul,mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left s ha)

abbrev Graph (V : Type) := V → V → Prop

structure Legal (G : Graph V) : Prop where
  asymm : ∀ ⦃i j⦄, G i j → ¬ G j i
  three : ∀ ⦃i j k⦄, G i j → G j k → ¬ G k i

def rev (G : Graph V) : Graph V := fun i j => G j i
def miss (G : Graph V) (i k : V) : Prop := i ≠ k ∧ ¬ G i k ∧ ¬ G k i
def route (G : Graph V) (i : V) (j k : V) : Prop := G j k ∧ miss G i k
def out (G : Graph V) (i : V) : Finset V := {j | G i j}

variable {G : Graph V} {i j k l : V}

omit [Fintype V] in
theorem Legal.rev (o : Legal G) : Legal (Opposite.rev G) where
  asymm := fun _ _ h => o.asymm h
  three := fun _ _ _ p q => o.three q p

omit [Fintype V] in
theorem four (o : Legal G) (a : G i j) (b : G j k) (c : G k l) (d : G l i) :
    miss G i k :=
  ⟨fun h => o.asymm a (h.symm ▸ b), o.three c d, o.three a b⟩

theorem mem_out : j ∈ out G i ↔ G i j := by simp [out]

def Charge (G : Graph V) (x y : V → ℝ) (a : V → V → ℝ) : Prop :=
  (∀ i j, G i j → 0 ≤ a i j ∧
    Witness (fun T => mass x (nbr (route G i) T)) y (out G i) j (a i j)) ∧
  (∀ i, ∑ j ∈ out G i, y j * a i j = mass x (nbr (route G i) (out G i)))

theorem choose_charge (G : Graph V) (hx : ∀ v, 0 < x v) (hy : ∀ v, 0 < y v) :
    ∃ a, Charge G x y a := by
  choose a ha using fun i =>
    coverage_rates (route G i) (out G i) hy (fun v => (hx v).le)
  exact ⟨a,fun i j h => (ha i).1 j (mem_out.mpr h),fun i => (ha i).2⟩

theorem opposite_bound (o : Legal G)
    (hx : ∀ v, 0 < x v) (hy : ∀ v, 0 < y v)
    {a b : V → V → ℝ} (ha : Charge G x y a) (hb : Charge (rev G) y x b)
    (hij : G i j) (hjk : G j k) (hkl : G k l) (hli : G l i) :
    1 ≤ a i j * b l k := by
  obtain ⟨h0,h⟩ := ha.1 i j hij
  refine cross_bound hy hx h0 h (hb.1 l k hkl).2 ?_ ⟨hjk,four o hij hjk hkl hli⟩
  intro u hu v hv
  have hi := mem_out.mp hu
  have hl : G v l := (mem_out (G := rev G)).mp hv
  exact ⟨fun z => ⟨z.1,four o.rev hl z.1 hi hli⟩,
    fun z => ⟨z.1,four o hi z.1 hl hli⟩⟩

end Opposite
end

/- OptCost -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


abbrev Pair (V : Type) := V × V

def load (G : Graph V) (x y : V → ℝ) (e : Pair V) : ℝ :=
  if G e.1 e.2 then x e.1 * y e.2 else 0

def holes (G : Graph V) (x : V → ℝ) : ℝ :=
  ∑ i, x i * mass x (out (miss G) i)

def across (G : Graph V) (e f : Pair V) : Prop :=
  G e.1 e.2 ∧ G e.2 f.1 ∧ G f.1 f.2 ∧ G f.2 e.1

def Admissible (G : Graph V) (z : Pair V → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧ (∀ e f, across G e f → 1 ≤ z e * z f)

variable {G : Graph V} {x y : V → ℝ}

omit [Fintype V] in
theorem load_nn (G : Graph V) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (e : Pair V) :
    0 ≤ load G x y e := by
  unfold load
  split
  · exact mul_nonneg (hx _).le (hy _).le
  · exact le_rfl

theorem holes_rev (G : Graph V) (x : V → ℝ) : holes (rev G) x = holes G x := by
  have h : miss (rev G) = miss G := by
    funext i j
    simp [miss,rev,and_comm]
  simp [holes,h]

theorem holes_nn (G : Graph V) (hx : ∀ i, 0 < x i) : 0 ≤ holes G x :=
  sum_nonneg fun _ _ => mul_nonneg (hx _).le (mass_nn (fun v => (hx v).le) _)

theorem price_bound (hx : ∀ i, 0 < x i)
    {a : V → V → ℝ} (ha : Charge G x y a) :
    ∑ e : Pair V, load G x y e * a e.1 e.2 ≤ holes G x := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  have h : nbr (route G i) (out G i) ⊆ out (miss G) i := by
    intro k hk
    obtain ⟨j,_,_,h⟩ := mem_nbr.mp hk
    exact mem_out.mpr h
  have v := mul_le_mul_of_nonneg_left (mass_mono (fun j => (hx j).le) h) (hx i).le
  rw [← ha.2, mul_sum] at v
  refine le_trans (le_of_eq ?_) v
  rw [out,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [load,ite_mul,zero_mul,mul_assoc]

theorem rev_price (hy : ∀ i, 0 < y i)
    {b : V → V → ℝ} (hb : Charge (rev G) y x b) :
    ∑ e : Pair V, load G x y e * b e.2 e.1 ≤ holes G y := by
  have t := price_bound hy hb
  rw [holes_rev,Fintype.sum_prod_type_right] at t
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) t
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [load,rev,mul_comm (y j) (x i)]

theorem geometric_cost (w a b : Pair V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ w i * a i) (hb : ∀ i, 0 ≤ w i * b i) :
    (∑ e, w e * √(a e * b e)) ^ 2 ≤ (∑ e, w e * a e) * (∑ e, w e * b e) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(w i * a i)) (fun i => √(w i * b i))
  have f (i) : √(w i * a i) * √(w i * b i) = w i * √(a i * b i) := by
    rw [← Real.sqrt_mul (ha i),mul_mul_mul_comm,Real.sqrt_mul (mul_self_nonneg _),
      Real.sqrt_mul_self (hw i)]
  simp_rw [f,Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at h
  exact h

theorem cost_bound (o : Legal G) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∃ z, Admissible G z ∧
      (∑ e : Pair V, load G x y e * z e)^2 ≤ holes G x * holes G y := by
  obtain ⟨a, ha⟩ := choose_charge G hx hy
  obtain ⟨b, hb⟩ := choose_charge (rev G) hy hx
  let z := fun e : Pair V => √(a e.1 e.2 * b e.2 e.1)
  refine ⟨z,⟨fun e => Real.sqrt_nonneg _,?_⟩,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨h1,h2,h3,h4⟩
    have u := opposite_bound o hx hy ha hb h1 h2 h3 h4
    have v := opposite_bound o hx hy ha hb h3 h4 h1 h2
    have a0 := (ha.1 i j h1).1
    have b0 := (hb.1 j i h1).1
    dsimp only [z]
    rw [← Real.sqrt_mul (mul_nonneg a0 b0),Real.one_le_sqrt]
    calc
      _ ≤ (a i j * b l k) * (a k l * b j i) := one_le_mul_of_one_le_of_one_le u v
      _ = _ := by ring
  · have h1 (e : Pair V) : 0 ≤ load G x y e * a e.1 e.2 := by
      by_cases h : G e.1 e.2
      · exact mul_nonneg (load_nn _ hx hy _) (ha.1 _ _ h).1
      simp [load,h]
    have h2 (e : Pair V) : 0 ≤ load G x y e * b e.2 e.1 := by
      by_cases h : G e.1 e.2
      · exact mul_nonneg (load_nn _ hx hy _) (hb.1 _ _ h).1
      simp [load,h]
    exact (geometric_cost (load G x y) (fun e => a e.1 e.2) (fun e => b e.2 e.1)
      (load_nn _ hx hy) h1 h2).trans
        (mul_le_mul (price_bound hx ha) (rev_price hy hb) (sum_nonneg fun e _ => h2 e)
          (holes_nn _ hx))

end Opposite
end

/- OptFlow -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


abbrev Flow (V : Type) := Pair V → Pair V → ℝ

structure Transport (G : Graph V) (x y : V → ℝ) (P : Flow V) : Prop where
  nn : ∀ e f, 0 ≤ P e f
  allowed : ∀ e f, P e f ≠ 0 → across G e f
  capacity : ∀ e, ∑ f, P e f ≤ load G x y e

def score (P : Flow V) : ℝ := ∑ e, ∑ f, √(P e f * P f e)
def total (G : Graph V) (x y : V → ℝ) : ℝ := ∑ e, load G x y e

variable {G : Graph V} {x y : V → ℝ} {P : Flow V}

theorem transport_weak_duality (h : Transport G x y P)
    {z : Pair V → ℝ} (hz : Admissible G z) :
    score P ≤ ∑ e, load G x y e * z e := by
  have loc (e f) : 2 * √(P e f * P f e) ≤ P e f * z e + P f e * z f := by
    have b := mul_nonneg (h.nn e f) (hz.1 e)
    have c := mul_nonneg (h.nn f e) (hz.1 f)
    by_cases hv : P e f = 0
    · simpa [hv] using c
    have d : P e f * P f e ≤ P e f * z e * (P f e * z f) := by
      rw [mul_mul_mul_comm]
      exact le_mul_of_one_le_right (mul_nonneg (h.nn e f) (h.nn f e))
        (hz.2 e f (h.allowed _ _ hv))
    have sq := Real.sq_sqrt (mul_nonneg (h.nn e f) (h.nn f e))
    apply le_of_sq_le_sq _ (add_nonneg b c)
    nlinarith only [sq,d,sq_nonneg (P e f * z e - P f e * z f)]
  have q := sum_le_sum (s := univ) fun e _ =>
    sum_le_sum (s := univ) fun f _ => loc e f
  simp only [← mul_sum,sum_add_distrib] at q
  rw [sum_comm (f := fun e f => P f e * z f)] at q
  have v : (∑ e, ∑ f, P e f * z e) ≤ ∑ e, load G x y e * z e := by
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.capacity e) (hz.1 e)
  unfold score
  linarith only [q,v]

theorem transport_bound (o : Legal G) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : Transport G x y P) : score P ^ 2 ≤ holes G x * holes G y := by
  obtain ⟨z,hz,c⟩ := cost_bound o hx hy
  have a : 0 ≤ score P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
  exact (pow_le_pow_left₀ a (transport_weak_duality h hz) 2).trans c

theorem balanced_bound (o : Legal G) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : Transport G x y P) (sym : ∀ e f, P e f = P f e)
    (full : ∀ e, ∑ f, P e f = load G x y e) :
    total G x y ^ 2 ≤ holes G x * holes G y := by
  have t : total G x y = score P := by
    refine sum_congr rfl fun e _ => ?_
    rw [← full e]
    refine sum_congr rfl fun f _ => ?_
    rw [← sym e f,Real.sqrt_mul_self (h.nn e f)]
  rw [t]
  exact transport_bound o hx hy h

#print axioms Opposite.cost_bound
#print axioms Opposite.transport_bound
#print axioms Opposite.balanced_bound

end Opposite
end

/- OptEnergy -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {G : Graph V} {x y : V → ℝ} {P : Flow V}

theorem total_out (G : Graph V) (x y : V → ℝ) :
    total G x y = ∑ i, x i * mass y (out G i) := by
  rw [total,Fintype.sum_prod_type]
  simp [load,mass,out,sum_filter,mul_sum]

theorem total_in (G : Graph V) (x y : V → ℝ) :
    total G x y = ∑ j, y j * mass x (out (rev G) j) := by
  rw [total,Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  rw [mass,out,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : G j i
  · simp [load,rev,e,mul_comm]
  · simp [load,rev,e]

theorem partition (o : Legal G) (x : V → ℝ) :
    holes G x + 2 * total G x x + ∑ i, x i ^ 2 = (∑ i, x i) ^ 2 := by
  have cell (i j : V) :
      load (miss G) x x (i,j) + load G x x (i,j) + load G x x (j,i)
        + (if j = i then x i ^ 2 else 0) = x i * x j := by
    by_cases h : j = i
    · subst j
      have h' : ¬G i i := fun v => o.asymm v v
      simp [load,miss,h',sq]
    have h' := Ne.symm h
    by_cases a : G i j
    · simp [load,miss,a,o.asymm a,h]
    by_cases b : G j i
    · simp [load,miss,a,b,h,mul_comm]
    simp [load,miss,a,b,h,h']
  have w := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => cell i j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,← sum_mul] at w
  have a : holes G x = total (miss G) x x := (total_out _ _ _).symm
  rw [a,two_mul,← add_assoc,sq (∑ i, x i)]
  rw [total, Fintype.sum_prod_type]
  have t1 := Fintype.sum_prod_type (load G x x)
  have t2 := Fintype.sum_prod_type_right (load G x x)
  unfold total
  rw [← t1,← t2] at w
  exact w

theorem transport_add (o : Legal G) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : Transport G x y P) : 2 * score P ≤ holes G x + holes G y := by
  have v := transport_bound o hx hy h
  exact le_of_sq_le_sq (by nlinarith only [v,sq_nonneg (holes G x - holes G y)])
    (add_nonneg (holes_nn _ hx) (holes_nn _ hy))

def count (V : Type) [Fintype V] : ℝ := Fintype.card V

def Regular (G : Graph V) (d : ℝ) : Prop :=
  ∀ i, ((out G i).card : ℝ) = d

def Stationary (G : Graph V) (x : V → ℝ) (d : ℝ) : Prop :=
  (∑ i, x i) = count V ∧ ∀ i, mass x (out (rev G) i) = d * x i

variable {d : ℝ}

theorem total_regular (hd : Regular G d) (x : V → ℝ) :
    total G x (fun _ => 1) = (∑ i, x i) * d := by
  rw [total_out,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp [mass,hd i]

theorem total_stationary (hs : Stationary G x d) :
    total G x x = d * ∑ i, x i^2 := by
  rw [total_in,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs.2 i]
  ring

theorem variance (hx : (∑ i, x i) = count V) :
    ∑ i, (x i - 1)^2 = (∑ i, x i ^ 2) - count V := by
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib]
  simp [← mul_sum,hx,count]
  ring

theorem regular_gap (o : Legal G) (hx : ∀ i, 0 < x i)
    (hd : Regular G d) (hs : Stationary G x d) (h : Transport G x (fun _ => 1) P) :
    count V * (3*d+1-count V) + (d+1/2) * (∑ i, (x i-1)^2)
      ≤ total G x (fun _ => 1) - score P := by
  have v := transport_add o hx (fun _ => zero_lt_one) h
  have a := partition o x
  have b := partition o (fun _ => 1)
  rw [total_stationary hs,hs.1] at a
  rw [total_regular hd] at b
  have n : (∑ _ : V, (1:ℝ)) = count V := by simp [count]
  simp only [one_pow,n] at b
  rw [variance hs.1,total_regular hd,hs.1]
  linarith only [a,b,v]

theorem degree_bound [Nonempty V] (o : Legal G) (hx : ∀ i, 0 < x i)
    (hd : Regular G d) (hs : Stationary G x d) (h : Transport G x (fun _ => 1) P)
    (sym : ∀ e f, P e f = P f e)
    (full : ∀ e, ∑ f, P e f = load G x (fun _ => 1) e) :
    3*d+1 ≤ count V := by
  have t : total G x (fun _ => 1) = score P := by
    refine sum_congr rfl fun e _ => ?_
    rw [← full e]
    refine sum_congr rfl fun f _ => ?_
    rw [← sym e f,Real.sqrt_mul_self (h.nn e f)]
  have dn : 0 ≤ d := by
    obtain ⟨i⟩ := ‹Nonempty V›
    rw [← hd i]
    positivity
  have n : 0 < count V := by unfold count; positivity
  have a : 0 ≤ (d+1/2) * ∑ i, (x i-1)^2 := by positivity
  have v := regular_gap o hx hd hs h
  rw [t, sub_self] at v
  by_contra! bad
  have w := mul_pos n (sub_pos.mpr bad)
  linarith only [a,w,v]

#print axioms Opposite.regular_gap
#print axioms Opposite.degree_bound
end Opposite
end

/- OptDefect -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {G : Graph V} {x y : V → ℝ} {P : Flow V}

def Defect (G : Graph V) (x y : V → ℝ) (P : Flow V) : ℝ :=
  (∑ e, (load G x y e - ∑ f, P e f)) +
    (∑ e, ∑ f, (√(P e f) - √(P f e)) ^ 2)/2

theorem defect_eq (h : Transport G x y P) :
    Defect G x y P = total G x y - score P := by
  have a (e f) : (√(P e f) - √(P f e)) ^ 2 =
      P e f - 2 * √(P e f * P f e) + P f e := by
    rw [sub_sq,Real.sq_sqrt (h.nn _ _),Real.sq_sqrt (h.nn _ _),
      Real.sqrt_mul (h.nn _ _),mul_assoc]
  unfold Defect total score
  simp_rw [a,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_comm (f := fun e f => P f e)]
  ring

def Flat (G : Graph V) (x : V → ℝ) (W h : ℝ) : Prop :=
  (∑ i, x i) = W ∧ ∀ i, 3 * mass x (out G i) + x i = W + h

variable {W h : ℝ}

theorem flat_out (hy : Flat G y W h) (x : V → ℝ) :
    3 * total G x y = (W+h) * (∑ i, x i) - ∑ i, x i * y i := by
  rw [total_out,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hy.2 i]
  ring

theorem flat_holes (o : Legal G) (hx : Flat G x W h) :
    3 * holes G x = W^2 - 2*W*h - ∑ i, x i^2 := by
  have a := partition o x
  have b := flat_out hx x
  simp only [hx.1,← sq] at a b
  linarith only [a,b]

theorem critical_gap (o : Legal G) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (hx : Flat (rev G) x W h) (hy : Flat G y W h)
    (hp : Transport G x y P) :
    W*h + (∑ i, (x i - y i)^2)/6 ≤ Defect G x y P := by
  have a := flat_holes o.rev hx
  rw [holes_rev] at a
  have b := flat_holes o hy
  have c := flat_out hy x
  rw [hx.1] at c
  have t := transport_add o px py hp
  rw [defect_eq hp]
  simp_rw [sub_sq,mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [a,b,c,t]

theorem count_gap (o : Legal G) (hp : Transport G (fun _ => 1) (fun _ => 1) P) :
    3 * total G (fun _ => 1) (fun _ => 1) - count V * (count V - 1)
      ≤ Defect G (fun _ => 1) (fun _ => 1) P := by
  have t := transport_add o (fun _ => zero_lt_one) (fun _ => zero_lt_one) hp
  have a := partition o (fun _ => 1)
  have n : (∑ _ : V, (1:ℝ)) = count V := by simp [count]
  simp only [one_pow,n] at a
  rw [defect_eq hp]
  linarith only [t,a]

#print axioms Opposite.critical_gap
#print axioms Opposite.count_gap

end Opposite
end

/- OptQuota -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {E : Finset V} {x a : V → ℝ} {g : Finset V → ℝ}

omit [Fintype V] in
theorem witness_sum (hx : ∀ v, 0 < x v) (hs : Sub g)
    (ha : ∀ i ∈ E, Witness g x E i (a i)) (P : Finset V) (hp : P ⊆ E) :
    g E - g (E \ P) ≤ ∑ i ∈ P, x i * a i := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hn : P.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image P a hn
      obtain ⟨S,hS,his,h⟩ := ha i (hp hi)
      have hU : P ∩ S ⊆ P := inter_subset_left
      have h' := ih (P \ (P ∩ S)) (sdiff_ssubset hU ⟨i,mem_inter.mpr ⟨hi,his⟩⟩)
        (sdiff_subset.trans hp)
      have r := hs S (E \ P)
      have u : S ∪ E \ P = E \ (P \ (P ∩ S)) := by
        ext j
        simp only [mem_union,mem_sdiff,mem_inter]
        have v : j ∈ S → j ∈ E := fun hj => hS hj
        tauto
      have e : S \ (S ∩ (E \ P)) = P ∩ S := by
        ext j
        simp only [mem_sdiff,mem_inter]
        have v : j ∈ S → j ∈ E := fun hj => hS hj
        tauto
      have z := h (S ∩ (E \ P)) inter_subset_left
      rw [e,mass,mul_comm,sum_mul] at z
      have c := z.trans (sum_le_sum (s := P ∩ S) fun j hj =>
        mul_le_mul_of_nonneg_left (hmin j (mem_inter.mp hj).1) (hx j).le)
      rw [u] at r
      linarith only [r,h',c,sum_sdiff (f := fun j => x j * a j) hU]
    · simp [not_nonempty_iff_eq_empty.mp hn]

omit [Fintype V] in
theorem witness_quota (hx : ∀ v, 0 < x v) (hs : Sub g)
    (ha : ∀ i ∈ E, Witness g x E i (a i)) (ht : ∑ i ∈ E, x i * a i = g E)
    (P : Finset V) (hp : P ⊆ E) : ∑ i ∈ P, x i * a i ≤ g P := by
  have q := witness_sum hx hs ha (E \ P) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hp] at q
  linarith only [q,ht,sum_sdiff (f := fun j => x j * a j) hp]

theorem cover_sub (L : Graph V) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i) :
    Sub (fun T => mass y (nbr L T)) := by
  intro S T
  have hu : nbr L (S ∪ T) = nbr L S ∪ nbr L T := by
    ext z
    simp only [mem_nbr,mem_union]
    constructor
    · rintro ⟨v,hv,h⟩
      exact hv.elim (fun h' => Or.inl ⟨v,h',h⟩) (fun h' => Or.inr ⟨v,h',h⟩)
    · rintro (⟨v,hv,h⟩|⟨v,hv,h⟩)
      · exact ⟨v,Or.inl hv,h⟩
      · exact ⟨v,Or.inr hv,h⟩
  have hi : nbr L (S ∩ T) ⊆ nbr L S ∩ nbr L T :=
    subset_inter (nbr_mono _ inter_subset_left) (nbr_mono _ inter_subset_right)
  dsimp
  rw [hu]
  exact (add_le_add (le_refl _) (mass_mono hy hi)).trans_eq
    (sum_union_inter (f := y))

end Opposite
end

/- OptCompare -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {L : Graph V} {u v f g : V → ℝ} {S : Finset V}

theorem hall_compare_set (hv : ∀ i, 0 ≤ v i)
    (h : ∀ T ⊆ S, mass u T ≤ mass v (nbr L T))
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (e : ∀ i ∈ S, ∀ j, L i j → f i ≤ g j) :
    ∑ i ∈ S, u i * f i ≤ ∑ j ∈ nbr L S, v j * g j := by
  induction S using Finset.strongInductionOn generalizing f g with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image S f hn
      have a := ih _ (erase_ssubset hi) (f := fun k => f k - f i) (g := fun k => g k - f i)
        (fun T hT => h T (hT.trans (erase_subset _ _)))
        (fun k hk => sub_nonneg.mpr (hmin k ((mem_erase.mp hk).2)))
        (fun k hk j hkj => sub_le_sub (e k ((mem_erase.mp hk).2) j hkj) (le_refl (f i)))
      have b : ∑ j ∈ nbr L (S.erase i), v j * (g j - f i) ≤
               ∑ j ∈ nbr L S, v j * (g j - f i) := by
        refine sum_le_sum_of_subset_of_nonneg (nbr_mono L (erase_subset i S)) ?_
        intro j hj _
        obtain ⟨k,hk,hkj⟩ := mem_nbr.mp hj
        exact mul_nonneg (hv j) (sub_nonneg.mpr ((hmin k hk).trans (e k hk j hkj)))
      have c := a.trans b
      have d : (∑ k ∈ S.erase i, u k * (f k - f i)) = ∑ k ∈ S, u k * (f k - f i) := by
        simpa using sum_erase_add S (fun k => u k * (f k - f i)) hi
      rw [d] at c
      simp only [mul_sub,sum_sub_distrib,← sum_mul] at c
      have t := mul_le_mul_of_nonneg_right (h S (Subset.refl _)) (hf i hi)
      unfold mass at t
      linarith only [c,t]
    · simp [not_nonempty_iff_eq_empty.mp hn,nbr]

theorem hall_compare (hv : ∀ i, 0 ≤ v i)
    (h : ∀ T, mass u T ≤ mass v (nbr L T))
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (e : ∀ i j, L i j → f i ≤ g j) :
    ∑ i, u i * f i ≤ ∑ j, v j * g j :=
  (hall_compare_set hv (S := univ) (fun T _ => h T) (fun i _ => hf i)
    (fun i _ => e i)).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => mul_nonneg (hv j) (hg j)))

theorem hall_am (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ T, mass u T ≤ mass v (nbr L T))
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (e : ∀ i j, L i j → 1 ≤ f i * g j) :
    2 * (∑ i, √(u i * w i)) ≤ (∑ i, w i * f i) + ∑ j, v j * g j := by
  have a := hall_compare hv h (fun i => inv_nonneg.mpr (hf i)) hg (fun i j hij => by
    have hh := e i j hij
    have p : 0 < f i := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (hg j)
    exact (inv_le_iff_one_le_mul₀ p).mpr (by rw [mul_comm]; exact hh))
  refine le_trans ?_ (add_le_add (le_refl _) a)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hn : (nbr L {i}).Nonempty
  · obtain ⟨j,hj⟩ := hn
    obtain ⟨k,hk,hkj⟩ := mem_nbr.mp hj
    rw [mem_singleton.mp hk] at hkj
    have p : 0 < f i := pos_of_mul_pos_left (zero_lt_one.trans_le (e i j hkj)) (hg j)
    have q : w i * f i * (u i * (f i)⁻¹) = u i * w i := by
      rw [mul_mul_mul_comm,mul_inv_cancel₀ p.ne',mul_one,mul_comm]
    have b := mul_nonneg (hw i) (hf i)
    have c := mul_nonneg (hu i) (inv_nonneg.mpr (hf i))
    apply le_of_sq_le_sq _ (add_nonneg b c)
    nlinarith only [q, Real.sq_sqrt (mul_nonneg (hu i) (hw i)),
      sq_nonneg (w i * f i - u i * (f i)⁻¹)]
  · have t := h {i}
    simp [not_nonempty_iff_eq_empty.mp hn,mass] at t
    simpa [le_antisymm t (hu i)] using mul_nonneg (hw i) (hf i)

end Opposite
end

/- OptGame -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


def Quota (L : Graph V) (y u : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ T, mass u T ≤ mass y (nbr L T)

def Prices (L : Graph V) (a b : V → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ ∀ i j, L i j → 1 ≤ a i * b j

def value (x u : V → ℝ) : ℝ := ∑ i, √(x i * u i)

def bill (x a : V → ℝ) : ℝ := ∑ i, x i * a i

variable {L : Graph V} {x y u v a b : V → ℝ}

omit [Fintype V] in
theorem Prices.rev (h : Prices L a b) : Prices (Opposite.rev L) b a :=
  ⟨h.2.1,h.1,fun i j e => by rw [mul_comm]; exact h.2.2 j i e⟩

theorem weak (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : Quota L y u) (p : Prices L a b) :
    2 * value x u ≤ bill x a + bill y b := by
  have w := hall_am h.1 hy h.2 hx p.1 p.2.1 p.2.2
  simp only [mul_comm (u _) (x _)] at w
  exact w

theorem optimal_side (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (L : Graph V) :
    ∃ a u : V → ℝ, (∀ i, 0 ≤ a i ∧
      Witness (fun T => mass y (nbr L T)) x univ i (a i)) ∧
      Quota L y u ∧ value x u = bill x (fun i => √(a i)) := by
  obtain ⟨a,p,q⟩ := coverage_rates L univ hx (fun j => (hy j).le)
  refine ⟨a,fun i => x i * a i,fun i => p i (mem_univ _),
    ⟨fun i => mul_nonneg (hx i).le (p i (mem_univ _)).1, ?_⟩,?_⟩
  · exact fun T => witness_quota hx (cover_sub L (fun j => (hy j).le))
      (fun i hi => (p i hi).2) q T (subset_univ _)
  · refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self (hx i).le]

theorem optimal_pair (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (L : Graph V) :
    ∃ u v a b, Quota L y u ∧ Quota (rev L) x v ∧ Prices L a b ∧
      value x u = bill x a ∧ value y v = bill y b ∧ bill x a = bill y b := by
  obtain ⟨a,u,ha,hu,eu⟩ := optimal_side hx hy L
  obtain ⟨b,v,hb,hv,ev⟩ := optimal_side hy hx (rev L)
  have p : Prices L (fun i => √(a i)) (fun i => √(b i)) := by
    refine ⟨fun i => Real.sqrt_nonneg _,fun j => Real.sqrt_nonneg _,?_⟩
    intro i j e
    rw [← Real.sqrt_mul (ha i).1,Real.one_le_sqrt]
    exact cross_bound hx hy (ha i).1 (ha i).2 (hb j).2 (fun _ _ _ _ => Iff.rfl) e
  refine ⟨_,_,_,_,hu,hv,p,eu,ev,?_⟩
  have c := weak (fun i => (hx i).le) (fun j => (hy j).le) hu p
  have d := weak (fun i => (hy i).le) (fun j => (hx j).le) hv p.rev
  linarith only [c,d,eu,ev]

theorem optimal_symmetric (hx : ∀ i, 0 < x i) (h : ∀ i j, L i j ↔ L j i) :
    ∃ u a, Quota L x u ∧ Prices L a a ∧ value x u = bill x a := by
  obtain ⟨a,u,ha,hu,eu⟩ := optimal_side hx hx L
  refine ⟨u,_,hu,⟨fun i => Real.sqrt_nonneg _,fun j => Real.sqrt_nonneg _,?_⟩,eu⟩
  intro i j e
  rw [← Real.sqrt_mul (ha i).1,Real.one_le_sqrt]
  exact cross_bound hx hx (ha i).1 (ha i).2 (ha j).2 (fun _ _ _ _ => h _ _) e

#print axioms Opposite.optimal_pair
#print axioms Opposite.optimal_symmetric

end Opposite
end

/- OptBound -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {L : Graph V} {x y u a b : V → ℝ}

theorem weak_mul (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : Quota L y u) (p : Prices L a b) :
    value x u ^ 2 ≤ bill x a * bill y b := by
  have v := hall_compare hy h.2 (fun i => inv_nonneg.mpr (p.1 i)) p.2.1
    (fun i j hij => by
      have hh := p.2.2 i j hij
      have t := pos_of_mul_pos_left (zero_lt_one.trans_le hh) (p.2.1 j)
      exact (inv_le_iff_one_le_mul₀ t).mpr (by rw [mul_comm]; exact hh))
  have r := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(x i * a i)) (fun i => √(u i * (a i)⁻¹))
  have w (i) : √(x i * a i) * √(u i * (a i)⁻¹) = √(x i * u i) := by
    by_cases hn : (nbr L {i}).Nonempty
    · obtain ⟨j,hj⟩ := hn
      obtain ⟨k,hk,hkj⟩ := mem_nbr.mp hj
      rw [mem_singleton.mp hk] at hkj
      have t := pos_of_mul_pos_left (zero_lt_one.trans_le (p.2.2 i j hkj)) (p.2.1 j)
      rw [← Real.sqrt_mul (mul_nonneg (hx i) (p.1 i)),mul_mul_mul_comm,
        mul_inv_cancel₀ t.ne',mul_one]
    have t := h.2 {i}
    simp [not_nonempty_iff_eq_empty.mp hn,mass] at t
    simp [le_antisymm t (h.1 i)]
  have ia (i) := mul_nonneg (hx i) (p.1 i)
  have ib (i) := mul_nonneg (h.1 i) (inv_nonneg.mpr (p.1 i))
  simp_rw [w,Real.sq_sqrt (ia _),Real.sq_sqrt (ib _)] at r
  exact r.trans (mul_le_mul_of_nonneg_left v (sum_nonneg fun i _ => ia i))

#print axioms Opposite.weak_mul

end Opposite
end

/- OptRatio -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


variable {L R : Graph V} {P Q : Finset V} {x y c d : V → ℝ} {a b : ℝ}

theorem ratio_transfer (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) (ha : 0 ≤ a)
    (h : ∀ T ⊆ P, mass c (nbr L P) - mass c (nbr L T) ≤ a * mass x (P \ T))
    (e : ∀ i ∈ P, ∀ j ∈ Q, L i j ↔ R j i)
    (r : ∀ i ∈ P, ∀ j ∈ Q, L i j → x i * y j ≤ c j * d i) :
    mass y (Q ∩ nbr L P) ≤ a * mass d (P ∩ nbr R Q) := by
  let M : Graph V := fun j i => R j i ∧ i ∈ P
  have hh (T) (ht : T ⊆ Q ∩ nbr L P) :
      mass c T ≤ mass (fun i => a * x i) (nbr M T) := by
    have v := loss_cross (Q := T) (R := R) hc h (fun i hi j hj =>
      e i hi j ((mem_inter.mp (ht hj)).1))
    have u : nbr M T = P ∩ nbr R T := by
      ext i
      simp only [mem_nbr,mem_inter,M]
      constructor
      · rintro ⟨j,hj,hij,hi⟩
        exact ⟨hi,j,hj,hij⟩
      · rintro ⟨hi,j,hj,hij⟩
        exact ⟨j,hj,hij,hi⟩
    rw [inter_eq_left.mpr (ht.trans inter_subset_right)] at v
    rw [u,mass,mass,← mul_sum]
    exact v
  have pos (j) (hj : j ∈ Q ∩ nbr L P) : 0 < c j := by
    obtain ⟨hj,hn⟩ := mem_inter.mp hj
    obtain ⟨i,hi,he⟩ := mem_nbr.mp hn
    exact pos_of_mul_pos_left ((mul_pos (hx i) (hy j)).trans_le (r i hi j hj he)) (hd i)
  have v := hall_compare_set (fun i => mul_nonneg ha (hx i).le) hh
    (f := fun j => y j / c j) (g := fun i => d i / x i)
    (fun j _ => div_nonneg (hy j).le (hc j)) (fun j hj i hij => by
      have hq := (mem_inter.mp hj).1
      have t := r i hij.2 j hq ((e i hij.2 j hq).mpr hij.1)
      exact (div_le_div_iff₀ (pos j hj) (hx i)).mpr
        (by rw [mul_comm,mul_comm (d i)]; exact t))
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (le_trans v ?_)
  · intro j hj
    exact (mul_div_cancel₀ (y j) (pos j hj).ne').symm
  have sub : nbr M (Q ∩ nbr L P) ⊆ P ∩ nbr R Q := by
    intro i hi
    obtain ⟨j,hj,hji,hi⟩ := mem_nbr.mp hi
    exact mem_inter.mpr ⟨hi,mem_nbr.mpr ⟨j,(mem_inter.mp hj).1,hji⟩⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mass_mono hd sub) ha)
  rw [mass,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_div_cancel₀ _ (hx i).ne']

theorem unequal_cross (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) (ha : 0 ≤ a)
    {E F : Finset V} {i j : V}
    (hw : Witness (fun S => mass c (nbr L S)) x E i a)
    (hz : Witness (fun T => mass d (nbr R T)) y F j b)
    (e : ∀ k ∈ E, ∀ l ∈ F, L k l ↔ R l k)
    (r : ∀ k ∈ E, ∀ l ∈ F, L k l → x k * y l ≤ c l * d k)
    (he : L i j) : 1 ≤ a * b := by
  obtain ⟨S,hS,hi,h⟩ := hw
  obtain ⟨T,hT,hj,k⟩ := hz
  have e' := fun u hu v hv => e u (hS hu) v (hT hv)
  have p := ratio_transfer (P := S) (Q := T) (R := R) hx hy hc hd ha h e'
    (fun u hu v hv => r u (hS hu) v (hT hv))
  have s := loss_cross hd k (fun v hv u hu => (e' u hu v hv).symm)
  have t : 0 < mass y (T ∩ nbr L S) :=
    mass_pos hy ⟨j,mem_inter.mpr ⟨hj,mem_nbr.mpr ⟨i,hi,he⟩⟩⟩
  apply le_of_mul_le_mul_right _ t
  rw [one_mul,mul_assoc]
  exact p.trans (mul_le_mul_of_nonneg_left s ha)

#print axioms Opposite.unequal_cross

end Opposite
end

/- OptSquare -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


/-- Edges on opposite sides are written (i,j) and (l,k). -/
def link (E F J H : Graph V) : Graph (Pair V) := fun e f =>
  E e.1 e.2 ∧ F f.1 f.2 ∧ J e.2 f.2 ∧ H e.1 f.1

def LocalCost (E J : Graph V) (x c a : Pair V → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧
  (∀ i j, E i j → Witness (fun T => mass (fun k => c (i,k)) (nbr J T))
    (fun k => x (i,k)) (out E i) j (a (i,j))) ∧
  bill x a ≤ ∑ e, c e

variable {E F J H : Graph V} {x y c d u : Pair V → ℝ}

theorem local_cost (E J : Graph V)
    (hx : ∀ e, 0 < x e) (hc : ∀ e, 0 ≤ c e) :
    ∃ a, LocalCost E J x c a := by
  choose a ha using fun i => coverage_rates J (out E i)
    (fun k => hx (i,k)) (fun k => hc (i,k))
  refine ⟨fun e => if E e.1 e.2 then a e.1 e.2 else 0, ?_, ?_, ?_⟩
  · intro e
    dsimp only
    split
    · rename_i h
      exact ((ha e.1).1 _ (mem_out.mpr h)).1
    · exact le_rfl
  · intro i j h
    dsimp only
    rw [ite_eq_left h]
    exact ((ha i).1 j (mem_out.mpr h)).2
  · rw [bill,Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    have h := mass_mono (fun k => hc (i,k)) (subset_univ (nbr J (out E i)))
    rw [← (ha i).2,out,sum_filter] at h
    simpa only [mul_ite,mul_zero,mass] using h

theorem square_prices (E F J H : Graph V)
    (hx : ∀ e, 0 < x e) (hy : ∀ e, 0 < y e)
    (hc : ∀ e, 0 ≤ c e) (hd : ∀ e, 0 ≤ d e)
    (r : ∀ i j l k, E i j → F l k → J j k → H i l →
      x (i,j) * y (l,k) ≤ c (i,k) * d (l,j)) :
    ∃ a b, Prices (link E F J H) a b ∧ bill x a ≤ ∑ e, c e ∧ bill y b ≤ ∑ e, d e := by
  obtain ⟨a,pa,ha,ca⟩ := local_cost E J hx hc
  obtain ⟨b,pb,hb,cb⟩ := local_cost F (rev J) hy hd
  refine ⟨a,b,⟨pa,pb,?_⟩,ca,cb⟩
  rintro ⟨i,j⟩ ⟨l,k⟩ ⟨h1,h2,h3,h4⟩
  exact unequal_cross (fun v => hx (i,v)) (fun v => hy (l,v))
    (fun v => hc (i,v)) (fun v => hd (l,v)) (pa (i,j))
    (ha i j h1) (hb l k h2) (fun _ _ _ _ => Iff.rfl)
    (fun j' hj k' hk w => r i j' l k' (mem_out.mp hj) (mem_out.mp hk) w h4) h3

theorem square_bound (hx : ∀ e, 0 < x e) (hy : ∀ e, 0 < y e)
    (hc : ∀ e, 0 ≤ c e) (hd : ∀ e, 0 ≤ d e)
    (r : ∀ i j l k, E i j → F l k → J j k → H i l →
      x (i,j) * y (l,k) ≤ c (i,k) * d (l,j))
    (h : Quota (link E F J H) y u) :
    value x u ^ 2 ≤ (∑ e, c e) * ∑ e, d e := by
  obtain ⟨a,b,p,ca,cb⟩ := square_prices E F J H hx hy hc hd r
  exact (weak_mul (fun e => (hx e).le) (fun e => (hy e).le) h p).trans
    (mul_le_mul ca cb (sum_nonneg fun e _ => mul_nonneg (hy e).le (p.2.1 e))
      (sum_nonneg fun e _ => hc e))

#print axioms Opposite.square_bound

end Opposite
end

/- OptTurn -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace Opposite

variable {V : Type} [Fintype V]


/-- Change coordinates from opposite sides to the two diagonals. -/
def turn (L : Graph (Pair V)) : Graph (Pair V) :=
  fun e f => L (e.1, f.2) (f.1, e.2)

omit [Fintype V] in
theorem turn_turn (L : Graph (Pair V)) : turn (turn L) = L := by
  funext e f
  rfl

variable {E F J H : Graph V} {x y p q u : Pair V → ℝ}

theorem value_nn {v w : V → ℝ} : 0 ≤ value v w := sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem diagonal_comparison (hx : ∀ e, 0 < x e) (hy : ∀ e, 0 < y e)
    (hp : ∀ e, 0 < p e) (hq : ∀ e, 0 < q e)
    (r : ∀ i j l k, E i j → F l k → J j k → H i l →
      x (i,j) * y (l,k) ≤ p (i,k) * q (l,j)) :
    ∃ v, Quota (turn (link E F J H)) q v ∧
      ∀ u, Quota (link E F J H) y u → value x u ≤ value p v := by
  obtain ⟨v,_,a,b,hv,_,s,ea,_,eb⟩ := optimal_pair hp hq (turn (link E F J H))
  refine ⟨v,hv,fun u hu => le_of_sq_le_sq ?_ value_nn⟩
  have t := square_bound hx hy
    (fun e => mul_nonneg (hp e).le (s.1 e)) (fun e => mul_nonneg (hq e).le (s.2.1 e))
    (fun i j l k e f g h => by
      rw [mul_mul_mul_comm]
      exact (r i j l k e f g h).trans (le_mul_of_one_le_right
        (mul_nonneg (hp (i,k)).le (hq (l,j)).le) (s.2.2 (i,k) (l,j) ⟨e,f,g,h⟩))) hu
  rw [ea,eb,sq (bill q b)]
  unfold bill at eb
  rw [eb] at t
  exact t

theorem diagonal_product (E F J H : Graph V) {s t v w : V → ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ j, 0 < t j)
    (hv : ∀ k, 0 < v k) (hw : ∀ l, 0 < w l) :
    ∃ z, Quota (turn (link E F J H)) (fun f => w f.1 * t f.2) z ∧
      ∀ u, Quota (link E F J H) (fun f => w f.1 * v f.2) u →
        value (fun e => s e.1 * t e.2) u ≤ value (fun e => s e.1 * v e.2) z := by
  exact diagonal_comparison
    (fun e => mul_pos (hs e.1) (ht e.2)) (fun f => mul_pos (hw f.1) (hv f.2))
    (fun e => mul_pos (hs e.1) (hv e.2)) (fun f => mul_pos (hw f.1) (ht f.2))
    (fun i j l k _ _ _ _ => by dsimp; exact le_of_eq (by ring))

#print axioms Opposite.diagonal_comparison
#print axioms Opposite.diagonal_product

end Opposite
end
