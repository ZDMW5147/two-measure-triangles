import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring

/-
A paired matching estimate across four vertex classes.
The final results control two sets breaking cycles in the out-neighborhoods.
-/

/- Generic -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {R I S T σ : Type*}

abbrev Vars (σ : Type*) := MvPolynomial σ ℚ
abbrev Coeff (σ : Type*) := FractionRing (Vars σ)

def mask (label : S × T → σ) (edge : S → T → Prop) (s : S) (t : T) : Coeff σ :=
  if edge s t then algebraMap (Vars σ) (Coeff σ) (MvPolynomial.X (label (s,t))) else 0

theorem minor [Fintype R] [DecidableEq R]
    (label : S × T → σ) (hl : Function.Injective label) (edge : S → T → Prop)
    (a : R → S) (b : R → T) (ha : Function.Injective a) (hb : Function.Injective b)
    (he : ∀ r, edge (a r) (b r)) :
    (Matrix.of fun r k => mask label edge (a k) (b r)).det ≠ 0 := by
  let M : Matrix R R (Vars σ) := Matrix.of fun r k =>
    if edge (a k) (b r) then MvPolynomial.X (label (a k,b r)) else 0
  let f : σ → ℚ := fun l => if ∃ i, label (a i,b i) = l then 1 else 0
  have hm : (MvPolynomial.eval f).mapMatrix M = 1 := by
    ext r k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, of_apply, Matrix.one_apply]
    by_cases h : r = k
    · subst k
      rw [ite_eq_left (he r), MvPolynomial.eval_X, ite_eq_left rfl]
      exact ite_eq_left ⟨r, rfl⟩
    · rw [ite_eq_right h]
      have hn : ¬ ∃ i, label (a i,b i) = label (a k,b r) := by
        rintro ⟨i, hi⟩
        obtain ⟨lk,lr⟩ := Prod.mk.inj (hl hi)
        exact h ((hb lr).symm.trans (ha lk))
      split
      · rw [MvPolynomial.eval_X]
        exact ite_eq_right hn
      · exact map_zero _
  have hn : M.det ≠ 0 := by
    intro hh
    have t := (MvPolynomial.eval f).map_det M
    rw [hh, map_zero, hm, Matrix.det_one] at t
    exact zero_ne_one t
  let ι := algebraMap (Vars σ) (Coeff σ)
  have hm' : ι.mapMatrix M = Matrix.of fun r k => mask label edge (a k) (b r) := by
    ext r k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, of_apply, mask]
    split
    · rfl
    · exact map_zero _
  rw [← hm', ← RingHom.map_det]
  exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).2 hn

theorem block_rank [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {K : Type*} [Field K] [Fintype R]
    (L : Matrix R (Sigma J) K) (b : (i : I) → J i → R)
    (M : (i : I) → Matrix (J i) (J i) K)
    (hin : ∀ i, Function.Injective (M i).mulVec)
    (heq : ∀ i r k, L (b i r) ⟨i,k⟩ = M i r k)
    (hne : ∀ i r j k, i ≠ j → L (b i r) ⟨j,k⟩ = 0) :
    L.rank = Fintype.card (Sigma J) := by
  have calc_row (v : Sigma J → K) (i : I) :
      (M i).mulVec (fun k => v ⟨i,k⟩) = fun r => (L.mulVec v) (b i r) := by
    funext r
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (f := fun j => ∑ k : J j, L (b i r) ⟨j,k⟩ * v ⟨j,k⟩)]
    · simp only [heq]
    · intro j _ hij
      simp [hne i r j _ (Ne.symm hij)]
  have inj : Function.Injective L.mulVecLin := by
    intro x y he
    change L.mulVec x = L.mulVec y at he
    funext v
    obtain ⟨i,j⟩ := v
    exact congrFun (hin i (a₁ := fun k => x ⟨i,k⟩) (a₂ := fun k => y ⟨i,k⟩)
      (by rw [calc_row x i, calc_row y i, he])) j
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj inj,
    Module.finrank_fintype_fun_eq_card]

end Pairing
end

/- Across -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {Q S T P σ : Type*} {J : Q → Type*}

abbrev Cells (U : Q → T → Prop) := {a : Q × T // U a.1 a.2}

structure Routes (A : Q → S → Prop) (B : S → T → Prop)
    (U : Q → T → Prop) (J : Q → Type*) where
  left : (i : Q) → J i → S
  right : (i : Q) → J i → T
  lInj : ∀ i, Function.Injective (left i)
  rInj : ∀ i, Function.Injective (right i)
  start : ∀ i j, A i (left i j)
  edge : ∀ i j, B (left i j) (right i j)
  finish : ∀ i j, U i (right i j)

variable {A : Q → S → Prop} {B : S → T → Prop} {U : Q → T → Prop}

def forward (w : Routes A B U J) (label : S × T → σ) :
    Matrix (Cells U) (Sigma J) (Coeff σ) :=
  Matrix.of fun a x =>
    if a.val.1 = x.1 then mask label B (w.left x.1 x.2) a.val.2 else 0

theorem forward_rank [Fintype Q] [Fintype T] [∀ i, Fintype (J i)]
    (w : Routes A B U J) (label : S × T → σ) (hl : Function.Injective label) :
    (forward w label).rank = Fintype.card (Sigma J) := by
  let b : (i : Q) → J i → Cells U := fun i j => ⟨(i, w.right i j), w.finish i j⟩
  let M : (i : Q) → Matrix (J i) (J i) (Coeff σ) := fun i =>
    Matrix.of fun r k => mask label B (w.left i k) (w.right i r)
  apply block_rank _ b M
  · intro i
    exact Matrix.mulVec_injective_of_det_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (minor label hl B (w.left i) (w.right i)
        (w.lInj i) (w.rInj i) (w.edge i)))
  · intro i r k
    simp [forward, b, M]
  · intro i r j k h
    simp [forward, b, h]

def flip (U : Q → T → Prop) : T → Q → Prop := fun k i => U i k

def swapCells (U : Q → T → Prop) : Cells U ≃ Cells (flip U) where
  toFun a := ⟨(a.val.2, a.val.1), a.property⟩
  invFun a := ⟨(a.val.2, a.val.1), a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem delta_cell [Fintype Q] [Fintype T] {K : Type*} [CommRing K]
    (U : Q → T → Prop) (i : Q) (k : T) (f : T → K) (g : Q → K)
    (h : g i ≠ 0 → f k ≠ 0 → U i k) :
    (∑ a : Cells U, (if a.val.2 = k then g a.val.1 else 0) *
      (if a.val.1 = i then f a.val.2 else 0)) = g i * f k := by
  have eq : ∀ a : Cells U, a.val ≠ (i,k) →
      (if a.val.2 = k then g a.val.1 else 0) *
      (if a.val.1 = i then f a.val.2 else 0) = 0 := by
    intro a ha
    by_cases h1 : a.val.1 = i
    · have h2 : a.val.2 ≠ k := fun h2 => ha (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]
  by_cases hU : U i k
  · let a : Cells U := ⟨(i,k),hU⟩
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [a]
    · intro a' _ h'
      exact eq a' (fun he => h' (Subtype.ext he))
  · rw [Finset.sum_eq_zero]
    · by_cases gi : g i = 0
      · rw [gi,zero_mul]
      · have fk : f k = 0 := by_contra fun hfk => hU (h gi hfk)
        rw [fk,mul_zero]
    · intro a _
      apply eq a
      intro he
      have ht := a.property
      rw [he] at ht
      exact hU ht

theorem mask_edge {label : S × T → σ} {s : S} {t : T}
    (h : mask label B s t ≠ 0) : B s t := by
  by_contra hn
  exact h (by simp [mask, hn])

/-- Opposite pairs of a cyclically ordered quadruple must fall in the designated sets. -/
theorem paired_count [Fintype Q] [Fintype S] [Fintype T] [Fintype P]
    {K : T → Type*} [∀ i, Fintype (J i)] [∀ k, Fintype (K k)]
    {C : T → P → Prop} {D : P → Q → Prop} (V : P → S → Prop)
    (w : Routes A B U J) (z : Routes C D (flip U) K)
    (hopp : ∀ i j k l, A i j → B j k → C k l → D l i → U i k ∧ V l j) :
    Fintype.card (Sigma K) + Fintype.card (Sigma J) ≤
      Fintype.card (Cells V) + Fintype.card (Cells U) := by
  let γ := (S × T) ⊕ (P × Q)
  let b : S × T → γ := Sum.inl
  let d : P × Q → γ := Sum.inr
  let L := forward w b
  let N := ((forward z d).submatrix (swapCells U) (Equiv.refl (Sigma K)))ᵀ
  let E : Matrix (Cells V) (Sigma J) (Coeff γ) :=
    Matrix.of fun a x =>
      if a.val.2 = w.left x.1 x.2 then mask d D a.val.1 x.1 else 0
  let H : Matrix (Sigma K) (Cells V) (Coeff γ) :=
    Matrix.of fun y a =>
      if a.val.1 = z.left y.1 y.2 then mask b B a.val.2 y.1 else 0
  have hr : L.rank = Fintype.card (Sigma J) := forward_rank w b (fun _ _ => Sum.inl.inj)
  have hn : N.rank = Fintype.card (Sigma K) := by
    dsimp only [N]
    rw [Matrix.rank_transpose, Matrix.rank_submatrix]
    exact forward_rank z d (fun _ _ => Sum.inr.inj)
  have hc : N * L = H * E := by
    ext y x
    let i := x.1
    let j := w.left x.1 x.2
    let k := y.1
    let l := z.left y.1 y.2
    let X := mask b B
    let Y := mask d D
    have eq₁ : (N * L) y x = Y l i * X j k := by
      rw [Matrix.mul_apply]
      apply delta_cell U i k (X j) (Y l)
      intro hd hb
      exact (hopp i j k l (w.start _ _) (mask_edge hb) (z.start _ _) (mask_edge hd)).1
    have eq₂ : (H * E) y x = Y l i * X j k := by
      rw [Matrix.mul_apply]
      simp_rw [mul_comm (H y _) (E _ x)]
      apply delta_cell V l j (fun v => X v k) (fun v => Y v i)
      intro hd hb
      exact (hopp i j k l (w.start _ _) (mask_edge hb) (z.start _ _) (mask_edge hd)).2
    exact eq₁.trans eq₂.symm
  have h := Matrix.rank_mul_ge N L
  rw [hn,hr,hc] at h
  exact h.trans (Nat.add_le_add_right
    ((Matrix.rank_mul_le_left H E).trans (Matrix.rank_le_card_width H)) _)

end Pairing
end

/- Cuts -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {V : Type*} [Fintype V]

abbrev Digraph (V : Type*) := V → V → Prop
abbrev Mass (V : Type*) := V → ℕ
abbrev Copies (w : Mass V) := (i : V) × Fin (w i)

structure Free (G : Digraph V) : Prop where
  asymm : ∀ ⦃i j⦄, G i j → ¬ G j i
  three : ∀ ⦃i j k⦄, G i j → G j k → ¬ G k i

def hole (G : Digraph V) (i k : V) : Prop := i ≠ k ∧ ¬ G i k ∧ ¬ G k i

def next (G : Digraph V) (i : V) : Finset V := {j | G i j}

def reach (G : Digraph V) (i : V) (S : Finset V) : Finset V :=
  {k | hole G i k ∧ ∃ j ∈ S, G j k}

def Fits (G : Digraph V) (s t e : Mass V) : Prop :=
  ∀ i, ∀ S ⊆ next G i, ∑ j ∈ S, s j ≤ (∑ k ∈ reach G i S, t k) + e i

def cost (G : Digraph V) (p s : Mass V) : ℕ :=
  ∑ i, p i * ∑ j ∈ next G i, s j

def liftArc (G : Digraph V) (p s : Mass V) (a : Copies p) (b : Copies s) : Prop :=
  G a.1 b.1

theorem sum_copies (p v : Mass V) :
    (∑ a : Copies p, v a.1) = ∑ i, p i * v i := by
  simp [Fintype.sum_sigma]

theorem count_copies (s : Mass V) (F : V → Prop) [DecidablePred F] :
    #{a : Copies s | F a.1} = ∑ i with F i, s i := by
  rw [Finset.card_filter, Finset.sum_filter]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : F i <;> simp [h]

theorem count_cells (G : Digraph V) (p t : Mass V) :
    Fintype.card (Cells (liftArc G p t)) = cost G p t := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  unfold cost
  rw [← sum_copies]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.card_filter]
  exact count_copies t (G i.1)

omit [Fintype V] in
theorem free_hole {G : Digraph V} (hf : Free G) {i j k l : V}
    (a : G i j) (b : G j k) (c : G k l) (d : G l i) : hole G i k := by
  refine ⟨?_,hf.three c d, hf.three a b⟩
  rintro rfl
  exact hf.asymm a b

omit [Fintype V] in
theorem hole_swap {G : Digraph V} {i j : V} (h : hole G i j) : hole G j i :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

def Eligible (G : Digraph V) (s : Mass V) (i : V) :=
  {a : Copies s // G i a.1}

instance elFin (G : Digraph V) (s : Mass V) (i : V) : Fintype (Eligible G s i) := by
  unfold Eligible
  infer_instance

def choices (G : Digraph V) (s t : Mass V) (n : ℕ) (i : V)
    (a : Eligible G s i) : Finset (Copies t ⊕ Fin n) :=
  {b | match b with
    | .inl b => hole G i b.1 ∧ G a.val.1 b.1
    | .inr _ => True}

theorem lifted_hall {G : Digraph V} {s t e : Mass V} (hf : Fits G s t e)
    (i : V) (L : Finset (Eligible G s i)) :
    L.card ≤ (L.biUnion (choices G s t (e i) i)).card := by
  by_cases he : L = ∅
  · simp [he]
  let S := L.image (fun a => a.val.1)
  have hS : S ⊆ next G i := by
    intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _, a.property⟩
  have hl : #L ≤ ∑ j ∈ S, s j := by
    calc
      #L ≤ #{a : Copies s | a.1 ∈ S} := by
        apply card_le_card_of_injOn (fun a => a.val)
        · intro a ha
          exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
        · exact fun _ _ _ _ h => Subtype.ext h
      _ = _ := by
        rw [count_copies s (fun j => j ∈ S)]
        simp
  let R : Finset (Copies t) := {b : Copies t | b.1 ∈ reach G i S}
  have hr : R.card = ∑ k ∈ reach G i S, t k := by
    unfold R
    rw [count_copies t (fun k => k ∈ reach G i S)]
    simp
  have hs : R.disjSum (univ : Finset (Fin (e i))) ⊆ L.biUnion (choices G s t (e i) i) := by
    intro z hz
    cases z with
    | inl b =>
      have hb : b.1 ∈ reach G i S := (mem_filter.mp (inl_mem_disjSum.mp hz)).2
      obtain ⟨hu,j,hj,hg⟩ := (mem_filter.mp hb).2
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hu,hg⟩⟩
    | inr b =>
      obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp he
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,trivial⟩⟩
  refine (hl.trans (hf i S hS)).trans (le_trans (le_of_eq ?_) (card_le_card hs))
  rw [card_disjSum,hr,card_univ,Fintype.card_fin]

/-- A packing records the left copies along with an injective choice of right copies. -/
structure Packed (G : Digraph V) (s t : Mass V) (i : V) where
  chosen : Finset (Copies s)
  arrow : ∀ a ∈ chosen, G i a.1
  pick : ↥chosen → Copies t
  good : ∀ a, hole G i (pick a).1 ∧ G a.val.1 (pick a).1
  uniq : Function.Injective pick

theorem pack_at {G : Digraph V} {s t e : Mass V} (hf : Fits G s t e)
    (i : V) : ∃ r : Packed G s t i, (∑ j ∈ next G i, s j) ≤ r.chosen.card + e i := by
  obtain ⟨f, hfi, hmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (choices G s t (e i) i)).mp (lifted_hall hf i)
  let ok : Eligible G s i → Prop := fun a => ∃ b, f a = Sum.inl b
  let L := univ.filter ok
  let E := univ.filter (fun a => ¬ok a)
  have he : E.card ≤ e i := by
    have h : ∀ a : ↥E, ∃ b, f a.val = Sum.inr b := by
      intro a
      cases hh : f a.val with
      | inl z => exact False.elim ((mem_filter.mp a.property).2 ⟨z,hh⟩)
      | inr z => exact ⟨z,rfl⟩
    choose g hg using h
    have hi : Function.Injective g := by
      intro a b heq
      apply Subtype.ext
      apply hfi
      rw [hg,hg,heq]
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hi
  let T : Finset (Copies s) := L.image (fun a => a.val)
  have ht : ∀ a : ↥T, ∃ b : Eligible G s i, b.val = a.val ∧ ok b := by
    intro a
    obtain ⟨b,hb,hba⟩ := mem_image.mp a.property
    exact ⟨b,hba,(mem_filter.mp hb).2⟩
  choose g hg using ht
  have hq : ∀ a, ∃ b, f (g a) = Sum.inl b := fun a => (hg a).2
  choose q hq using hq
  have inj : Function.Injective q := by
    intro a b hab
    have hh : g a = g b := hfi (by rw [hq,hq,hab])
    exact Subtype.ext ((hg a).1.symm.trans ((congrArg Subtype.val hh).trans (hg b).1))
  have good : ∀ a, hole G i (q a).1 ∧ G a.val.1 (q a).1 := by
    intro a
    have hh := hmem (g a)
    rw [hq] at hh
    rw [← (hg a).1]
    exact (mem_filter.mp hh).2
  refine ⟨⟨T,?_,q,good,inj⟩,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.property
  · have hc : T.card = L.card := card_image_of_injective _ Subtype.val_injective
    have ha : Fintype.card (Eligible G s i) = ∑ j ∈ next G i, s j := by
      unfold Eligible
      rw [Fintype.card_subtype]
      exact count_copies s (G i)
    have hh : L.card + E.card = Fintype.card (Eligible G s i) := by
      rw [← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not _
    change _ ≤ T.card + e i
    omega

end Pairing
end

/- Duality -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {V : Type*} [Fintype V]
variable {G : Digraph V} {p q s t e d : Mass V}

abbrev Slots (q : Mass V) (r : ∀ i, Packed G s t i) (a : Copies q) := ↥(r a.1).chosen

def routing (q : Mass V) (r : ∀ i, Packed G s t i) :
    Routes (liftArc G q s) (liftArc G s t) (liftArc (hole G) q t) (Slots q r) where
  left _ := Subtype.val
  right a := (r a.1).pick
  lInj _ := Subtype.val_injective
  rInj a := (r a.1).uniq
  start a b := (r a.1).arrow b.val b.property
  edge a b := ((r a.1).good b).2
  finish a b := ((r a.1).good b).1

def against (t : Mass V) (r : ∀ i, Packed G p q i) :
    Routes (liftArc G t p) (liftArc G p q) (flip (liftArc (hole G) q t)) (Slots t r) where
  left _ := Subtype.val
  right a := (r a.1).pick
  lInj _ := Subtype.val_injective
  rInj a := (r a.1).uniq
  start a b := (r a.1).arrow b.val b.property
  edge a b := ((r a.1).good b).2
  finish a b := hole_swap (((r a.1).good b).1)

def dot (q e : Mass V) : ℕ := ∑ i, q i * e i

theorem slots_bound (q : Mass V) (r : ∀ i, Packed G s t i)
    (hr : ∀ i, (∑ j ∈ next G i, s j) ≤ (r i).chosen.card + e i) :
    cost G q s ≤ Fintype.card (Sigma (Slots q r)) + dot q e := by
  have hh : Fintype.card (Sigma (Slots q r)) = ∑ i, q i * (r i).chosen.card := by
    rw [Fintype.card_sigma]
    simp only [Slots, Fintype.card_coe]
    exact sum_copies q (fun i => (r i).chosen.card)
  rw [hh]
  unfold cost dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (hr i)

/-- Two independent weighted Hall tests obey a common bound in a triangle-free orientation. -/
theorem paired (hg : Free G) (h₁ : Fits G s t e) (h₂ : Fits G p q d) :
    cost G q s + cost G t p ≤
      cost (hole G) q t + cost (hole G) p s + dot q e + dot t d := by
  choose r hr using pack_at h₁
  choose u hu using pack_at h₂
  have h := paired_count (liftArc (hole G) p s) (routing q r) (against t u)
    (fun _ _ _ _ a b c d => ⟨free_hole hg a b c d,free_hole hg d a b c⟩)
  rw [count_cells,count_cells] at h
  have hq := slots_bound q r hr
  have ht := slots_bound t u hu
  omega

theorem balanced (hg : Free G) (hf : Fits G s t (fun _ => 0)) :
    2 * cost G t s ≤ cost (hole G) t t + cost (hole G) s s := by
  have h := paired hg hf hf
  simpa [dot, two_mul] using h

end Pairing
end

/- Bounds -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {V : Type*} [Fintype V]
variable {G : Digraph V} {d : ℕ}

def solid (G : Digraph V) : ℕ := cost G (fun _ => 1) (fun _ => 1)

theorem solid_sum (G : Digraph V) :
    solid G = ∑ i, (next G i).card := by
  simp [solid, cost]

theorem flat (G : Digraph V) (a b : ℕ) :
    cost G (fun _ => a) (fun _ => b) = (a*b) * solid G := by
  rw [solid_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [sum_const, smul_eq_mul]
  ring

theorem solid_eq (hf : Free G) :
    solid (hole G) + solid G + solid G + Fintype.card V = Fintype.card V ^ 2 := by
  simp only [solid_sum, next, Finset.card_filter]
  have swap : (∑ i : V, ∑ j : V, if G i j then (1:ℕ) else 0)
      = ∑ i : V, ∑ j : V, if G j i then 1 else 0 := sum_comm
  conv_lhs => arg 1; arg 2; rw [swap]
  have hdiag : Fintype.card V = ∑ i : V, ∑ j : V, if i = j then (1:ℕ) else 0 := by
    simp
  conv_lhs => arg 2; rw [hdiag]
  have hall : Fintype.card V ^ 2 = ∑ _i : V, ∑ _j : V, (1:ℕ) := by simp [sq]
  rw [hall]
  simp only [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  by_cases hij : i = j
  · subst j
    have hi : ¬ G i i := fun h => hf.asymm h h
    simp [hole, hi]
  by_cases a : G i j
  · simp [a, hf.asymm a, hole, hij]
  by_cases b : G j i
  · simp [a,b,hole,hij]
  simp [a,b,hole,hij]

def loss (G : Digraph V) (i : V) : ℕ :=
  (next G i).powerset.sup fun S => S.card - (reach G i S).card

theorem loss_fit (G : Digraph V) : Fits G (fun _ => 1) (fun _ => 1) (loss G) := by
  intro i S hS
  have h : S.card - (reach G i S).card ≤ loss G i :=
    le_sup (f := fun S => S.card - (reach G i S).card) (mem_powerset.mpr hS)
  simp
  omega

def Regular (G : Digraph V) (d : ℕ) : Prop := ∀ i, (next G i).card = d

theorem holes (hf : Free G) (hr : Regular G d) (hn : Fintype.card V = 3*d) :
    solid G = Fintype.card V * d ∧ solid (hole G) + Fintype.card V = solid G := by
  have ha : solid G = Fintype.card V * d := by simp [solid_sum,hr _]
  have h := solid_eq hf
  have he : Fintype.card V ^ 2 = 3 * solid G := by rw [ha,hn]; ring
  exact ⟨ha, by omega⟩

def Local (G : Digraph V) : Prop :=
  ∀ i, ∀ S ⊆ next G i, S.Nonempty → ∃ j ∈ S, 3 * ((next G j) ∩ S).card < S.card

theorem local_expansion (hf : Free G) (hr : Regular G d) (hl : Local G)
    (i : V) {S : Finset V} (hs : S ⊆ next G i) (hne : S.Nonempty) :
    2*S.card + 1 ≤ 3*(reach G i S).card := by
  obtain ⟨j,hj,ht⟩ := hl i S hs hne
  have ha := (mem_filter.mp (hs hj)).2
  have hc : (next G j \ S) ⊆ (next G i \ S) ∪ reach G i S := by
    intro k hk
    obtain ⟨hjk,hk⟩ := mem_sdiff.mp hk
    have hb := (mem_filter.mp hjk).2
    by_cases h : G i k
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩,hk⟩)
    have hn : i ≠ k := by rintro rfl; exact hf.asymm ha hb
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,⟨hn,h,hf.three ha hb⟩,j,hj,hb⟩)
  have hh := le_trans (card_le_card hc) (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter (next G j) S
  have h₂ := card_sdiff_add_card_eq_card hs
  rw [hr] at h₁ h₂
  omega

theorem local_fit (hf : Free G) (hr : Regular G d) (hl : Local G) :
    Fits G (fun _ => 2*d+1) (fun _ => 3*d) (fun _ => 0) := by
  intro i S hS
  by_cases he : S = ∅
  · simp [he]
  have hs : S.card ≤ d := (card_le_card hS).trans_eq (hr i)
  have hm := Nat.mul_le_mul_left d (local_expansion hf hr hl i hS (ne_empty_iff_nonempty.mp he))
  simp only [sum_const,smul_eq_mul,add_zero]
  calc
    S.card * (2*d+1) = d * (2*S.card) + S.card := by ring
    _ ≤ d * (2*S.card+1) := by rw [mul_add,mul_one]; omega
    _ ≤ _ := hm.trans_eq (by ring)

theorem absolute_bound (hf : Free G) (hn : Fintype.card V = 3*d) (hr : Regular G d)
    (hl : Local G) : (5*d+1) * Fintype.card V ≤ (3*d) * ∑ i, loss G i := by
  have h := paired hf (loss_fit G) (local_fit hf hr hl)
  have hh := (holes hf hr hn).2
  simp only [flat,mul_one,one_mul,dot,mul_zero,sum_const_zero,add_zero,← Finset.mul_sum] at h
  rw [← hh] at h
  ring_nf at h ⊢
  omega

theorem relative_bound (hf : Free G) (hn : Fintype.card V = 3*d) (hr : Regular G d)
    (hd : 0 < d) (a b : ℕ)
    (hb : ∀ i, ∀ S ⊆ next G i, a * S.card ≤ b * (reach G i S).card) :
    (a*a+b*b) + 2*d*a*b ≤ d * (a*a+b*b) := by
  have hh : Fits G (fun _ => a) (fun _ => b) (fun _ => 0) := by
    intro i S hs
    simpa only [sum_const,smul_eq_mul,add_zero,mul_comm] using hb i S hs
  have h := balanced hf hh
  obtain ⟨ha,hu⟩ := holes hf hr hn
  have hp : 0 < Fintype.card V := by omega
  refine Nat.le_of_mul_le_mul_left ?_ hp
  simp only [flat] at h
  calc
    _ = Fintype.card V * (a*a+b*b) + 2 * (b*a * solid G) := by rw [ha]; ring
    _ ≤ _ := (Nat.add_le_add_left h _).trans_eq (by
      rw [← mul_assoc,← ha,← hu]; ring)

end Pairing
end

/- Cancel -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {V : Type*} [Fintype V]
variable {G : Digraph V} {x f g : V → ℤ}

def ind (G : Digraph V) (i j : V) : ℤ := if G i j then 1 else 0

def gain (G : Digraph V) (i j : V) : ℤ :=
  2 * ind G i j - ind G j i - ind (hole G) i j

def gap (G : Digraph V) (i j : V) : ℤ :=
  2 * (ind G i j + ind G j i) + 5 * ind (hole G) i j

def tilt (G : Digraph V) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, gain G i j * x j

def Within (G : Digraph V) (x f : V → ℤ) : Prop :=
  (∀ i, 0 ≤ x i - f i) ∧ (∀ i, 0 ≤ x i + 2 * f i) ∧
  ∀ i, ∀ S ⊆ next G i,
    (∑ j ∈ S, x j) - (∑ j ∈ reach G i S, x j) ≤
      (∑ j ∈ S, f j) + 2 * ∑ j ∈ reach G i S, f j

def demand (x f : V → ℤ) : Mass V := fun i => (x i - f i).toNat
def supply (x f : V → ℤ) : Mass V := fun i => (x i + 2 * f i).toNat

theorem Within.fits (h : Within G x f) :
    Fits G (demand x f) (supply x f) (fun _ => 0) := by
  intro i S hS
  rw [Nat.add_zero, ← Int.ofNat_le]
  simp only [Nat.cast_sum, demand, supply, Int.toNat_of_nonneg (h.1 _),
    Int.toNat_of_nonneg (h.2.1 _), sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have ht := h.2.2 i S hS
  omega

theorem zcost (G : Digraph V) (p q : Mass V) :
    (cost G p q : ℤ) = ∑ i, ∑ j, ind G i j * p i * q j := by
  simp only [cost, next, Nat.cast_sum, Int.natCast_mul, sum_filter, mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  by_cases h : G i j <;> simp [ind, h]

theorem summation (a b : V → V → ℤ)
    (h : ∀ i j, a i j + a j i = b i j + b j i) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, b i j := by
  have z : (∑ i, ∑ j, (a i j + a j i)) = ∑ i, ∑ j, (b i j + b j i) := by
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => h i j))
  simp only [sum_add_distrib] at z
  have h₁ : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := sum_comm
  have h₂ : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
  rw [h₁,h₂] at z
  omega

omit [Fintype V] in
theorem hole_sym (G : Digraph V) (i j : V) :
    ind (hole G) j i = ind (hole G) i j := by
  simp only [ind]
  rw [propext (show hole G j i ↔ hole G i j from ⟨hole_swap,hole_swap⟩)]

/-- The first variation involves only the degree margin of the original weighting. -/
theorem cancel (hg : Free G) (hf : Within G x f) (hk : Within G x g) :
    ∑ i, (2 * x i + f i + g i) * tilt G x i ≤ ∑ i, ∑ j, gap G i j * f i * g j := by
  have h := Int.ofNat_le.mpr (paired hg hf.fits hk.fits)
  simp only [dot, mul_zero, sum_const_zero, add_zero, Int.natCast_add] at h
  rw [← sub_nonpos] at h ⊢
  convert h using 1
  simp only [tilt, Finset.mul_sum, zcost, supply, demand, Int.toNat_of_nonneg (hf.1 _),
    Int.toNat_of_nonneg (hf.2.1 _), Int.toNat_of_nonneg (hk.1 _),
    Int.toNat_of_nonneg (hk.2.1 _), ← sum_add_distrib, ← sum_sub_distrib]
  apply summation
  intro i j
  simp only [gain, gap, hole_sym G i j]
  ring

omit [Fintype V] in
theorem gain_eq (hg : Free G) (i j : V) :
    gain G i j = 3 * ind G i j + (if i=j then 1 else 0) - 1 := by
  by_cases e : i = j
  · subst j
    have hi : ¬ G i i := fun h => hg.asymm h h
    simp [gain,ind,hole,hi]
  by_cases a : G i j
  · simp [gain,ind,hole,e,a,hg.asymm a]
  by_cases b : G j i <;> simp [gain,ind,hole,e,a,b]

omit [Fintype V] in
theorem gap_eq (hg : Free G) (i j : V) :
    gap G i j = 5 - (if i=j then 5 else 0) - 3*(ind G i j+ind G j i) := by
  by_cases e : i = j
  · subst j
    have hi : ¬ G i i := fun h => hg.asymm h h
    simp [gap,ind,hole,hi]
  by_cases a : G i j
  · simp [gap,ind,hole,e,a,hg.asymm a]
  by_cases b : G j i <;> simp [gap,ind,hole,e,a,b]

theorem tilt_eq (hg : Free G) (x : V → ℤ) (i : V) :
    tilt G x i = 3 * (∑ j ∈ next G i, x j) + x i - ∑ j, x j := by
  simp only [tilt, gain_eq hg, sub_mul, add_mul, mul_assoc, sum_sub_distrib,
    sum_add_distrib, one_mul, ← mul_sum]
  simp [next,ind,Finset.sum_filter,ite_mul]

theorem tilt_flat {d : ℕ} (hg : Free G) (hr : Regular G d) (a : ℤ) (i : V) :
    tilt G (fun _ => a) i = (3 * (d : ℤ) + 1 - Fintype.card V) * a := by
  rw [tilt_eq hg]
  simp only [sum_const, card_univ, hr _]
  ring

theorem total_gap (hg : Free G) (f g : V → ℤ) :
    (∑ i, ∑ j, gap G i j * f i * g j) =
    5 * (∑ i, f i) * (∑ i, g i) - 5 * (∑ i, f i * g i) -
      3 * (∑ i, ∑ j, (ind G i j + ind G j i) * f i * g j) := by
  have h (i j : V) :
      gap G i j * f i * g j = 5 * f i * g j - (if i=j then 5*(f i*g i) else 0)
        - 3 * ((ind G i j + ind G j i) * f i * g j) := by
    rw [gap_eq hg]
    by_cases e : i=j
    · subst j; simp only [↓reduceIte]; ring
    · simp only [ite_eq_right e]; ring
  simp only [h, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [← sum_mul, ← mul_sum]

end Pairing
end

/- Local -/
set_option autoImplicit false

noncomputable section
open Finset Matrix
namespace Pairing
open Classical

variable {V : Type*} [Fintype V] {d : ℕ} {G : Digraph V}
variable {a b : ℤ} {H : Finset V}

def splitMass (H : Finset V) (a b : ℤ) (v : V) : ℤ := if v ∈ H then a else b

omit [Fintype V] in
theorem cut_cost (H T : Finset V) (a b : ℤ) :
    (∑ j ∈ T, (a - splitMass H a b j)) = (a-b) * ((T \ H).card:ℤ) := by
  have e : T \ H = T.filter (fun j => j ∉ H) := by ext; simp
  rw [e, Finset.card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : j ∈ H <;> simp [splitMass,h]

def Sparse (G : Digraph V) (H : Finset V) (a b : ℤ) : Prop :=
  ∀ i, ∀ S ⊆ next G i \ H, S.Nonempty →
    ∃ j ∈ S, (a+2*b) * ((next G j ∩ S).card : ℤ) ≤ 3*b*(S.card:ℤ)

theorem small_loss (hg : Free G) (hr : Regular G d) (i : V) {S T : Finset V} {j : V}
    (ht : T ⊆ next G i) (hs : S ⊆ T) (hj : j ∈ S) :
    S.card ≤ (next G j ∩ S).card + (reach G i T).card := by
  have ha := (mem_filter.mp (ht (hs hj))).2
  have hc : (next G j \ S) ⊆ (next G i \ S) ∪ reach G i T := by
    intro k hk
    obtain ⟨hjk,hk⟩ := mem_sdiff.mp hk
    have hb := (mem_filter.mp hjk).2
    by_cases h : G i k
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩,hk⟩)
    have hn : i ≠ k := by rintro rfl; exact hg.asymm ha hb
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,⟨hn,h,hg.three ha hb⟩,j,hs hj,hb⟩)
  have h := le_trans (card_le_card hc) (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter (next G j) S
  have h₂ := card_sdiff_add_card_eq_card (hs.trans ht)
  rw [hr] at h₁ h₂
  omega

theorem local_within (hg : Free G) (hr : Regular G d) (hs : Sparse G H a b)
    (hb : 0 ≤ b) (ha : b ≤ a) :
    Within G (fun _ => a) (splitMass H a b) := by
  have h₁ (v : V) : b ≤ splitMass H a b v ∧ splitMass H a b v ≤ a := by
    unfold splitMass; split <;> omega
  unfold Within
  dsimp only
  refine ⟨fun v => by have := h₁ v; omega,fun v => by have := h₁ v; omega,?_⟩
  intro i T ht
  let S := T \ H
  have he : (a-b)*(S.card:ℤ) ≤ (a+2*b)*((reach G i T).card:ℤ) := by
    by_cases hz : S = ∅
    · rw [hz,card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by omega) (by omega)
    obtain ⟨j,hj,hj'⟩ := hs i S (sdiff_subset_sdiff ht (le_refl H)) (ne_empty_iff_nonempty.mp hz)
    have h := small_loss hg hr i (S := S) ht sdiff_subset hj
    have hd : (S.card:ℤ) ≤ ((next G j ∩ S).card:ℤ) + ((reach G i T).card:ℤ) := by omega
    have hw := mul_le_mul_of_nonneg_left hd (show 0 ≤ a+2*b by omega)
    calc
      _ = (a+2*b)*(S.card:ℤ) - 3*b*(S.card:ℤ) := by ring
      _ ≤ _ := by rw [mul_add] at hw; omega
  have hm : (a+2*b)*((reach G i T).card:ℤ) ≤
      ∑ k ∈ reach G i T, (a + 2 * splitMass H a b k) := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun k _ => by have := h₁ k; omega)
  have hc := (cut_cost H T a b).le.trans (he.trans hm)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hc
  omega

def share (H : Finset V) (i : V) : ℕ := if i ∈ H then 1 else 0

omit [Fintype V] in
theorem share_mass (H : Finset V) (i : V) :
    (share H i : ℤ) = splitMass H 1 0 i := by
  by_cases h : i ∈ H <;> simp [share,splitMass,h]

def CutsCycles (G : Digraph V) (H : Finset V) : Prop :=
  ∀ i, ∀ S ⊆ next G i \ H, S.Nonempty → ∃ j ∈ S, next G j ∩ S = ∅

theorem cut_within (hg : Free G) (hr : Regular G d) (hs : CutsCycles G H) :
    Within G (fun _ => 1) (fun i => (share H i : ℤ)) := by
  simp only [share_mass]
  apply local_within hg hr _ (by decide) (by decide)
  intro i S hS hn
  obtain ⟨j,hj,he⟩ := hs i S hS hn
  exact ⟨j,hj,by simp [he]⟩

theorem in_share (H : Finset V) : (∑ i, (share H i : ℤ)) = H.card := by
  simp only [share_mass, splitMass]
  rw [← Finset.sum_filter]
  simp

theorem cross_share (H L : Finset V) :
    (∑ i, (share H i : ℤ) * share L i) = (H ∩ L).card := by
  rw [← in_share]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ H <;> by_cases l : i ∈ L <;> simp [share,h,l]

theorem arc_count (G : Digraph V) (p q : Mass V) :
    (∑ i, ∑ j, (ind G i j + ind G j i) * (p i : ℤ) * q j) =
      (cost G p q : ℤ) + cost G q p := by
  rw [zcost,zcost]
  simp only [add_mul,sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => by ring)

/-- Two sets that separately break all cycles in every outgoing neighborhood. -/
theorem transversal (hg : Free G) (hr : Regular G d)
    {L : Finset V} (hs : CutsCycles G H) (hl : CutsCycles G L) :
    (2*(Fintype.card V : ℤ) + H.card + L.card) * (3*(d:ℤ)+1-Fintype.card V) +
      5 * (H ∩ L).card + 3 * ((cost G (share H) (share L):ℤ) + cost G (share L) (share H)) ≤
      5 * (H.card:ℤ) * L.card := by
  have h := cancel hg (cut_within hg hr hs) (cut_within hg hr hl)
  rw [total_gap hg, in_share,in_share,cross_share,arc_count] at h
  simp only [tilt_flat hg hr, ← sum_mul, sum_add_distrib, in_share, sum_const,
    card_univ, mul_one] at h
  have e : Fintype.card V • (2:ℤ) = 2 * (Fintype.card V:ℤ) := by
    rw [nsmul_eq_mul,mul_comm]
  rw [e] at h
  omega

theorem diagonal (hg : Free G) (hr : Regular G d) (hn : Fintype.card V = 3*d)
    (hs : CutsCycles G H) :
    2 * Fintype.card V + 7 * H.card + 6 * cost G (share H) (share H) ≤ 5 * H.card^2 := by
  have h := transversal hg hr hs hs
  have h₁ : 3*(d:ℤ)+1-Fintype.card V = 1 := by omega
  rw [h₁,mul_one,inter_self] at h
  rw [← Int.ofNat_le]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, sq]
  rw [mul_assoc] at h
  omega

end Pairing
end

#print axioms Pairing.paired_count
#print axioms Pairing.paired
#print axioms Pairing.balanced
#print axioms Pairing.absolute_bound
#print axioms Pairing.relative_bound
#print axioms Pairing.cancel
#print axioms Pairing.transversal
#print axioms Pairing.diagonal
