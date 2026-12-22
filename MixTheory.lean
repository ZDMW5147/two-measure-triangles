module

public import FiveHalves

/-
A two-measure inequality for directed triangles.
Conditional linear inequalities, squares of weighted sums and evaluation.
All tables in this module are variables.
-/

@[expose] public section
set_option autoImplicit false

/- Aggregate estimates and three-position identities. -/

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

variable {G : Graph V} {x p : Weights V} {b : ℝ}

theorem System.pointwise (h : System G x p b) (i : V) :
    step G p i + (1-b) * step (back G) p i ≤ total p - (1-b) := by
  linarith [h.reverse_bound i,h.orient.partition p i]

theorem System.x_lower [Nonempty V] (h : System G x p b) : 1 ≤ b * total x := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨j,_,lim⟩ := h.forward _ h.nn ⟨i,h.positive i⟩
  exact (h.load j).trans lim

theorem System.average (h : System G x p b) {y : Weights V} (hy : 0 ≤ y) :
    pair y (step G p) + (1-b) * pair y (step (back G) p) ≤
      total y * (total p - (1-b)) := by
  unfold pair total
  rw [mul_sum,← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  simpa [total,mul_add,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_left (h.pointwise i) (show 0 ≤ y i from hy i)

theorem System.moment_p (h : System G x p b) :
    (2-b) * pair p (step G p) ≤ total p * (total p - (1-b)) := by
  have a := h.average h.nonneg
  rw [← transpose] at a
  linarith

theorem System.mixed (h : System G x p b) :
    total p + pair x (step G p) + pair p (step G p) = total p * total x := by
  have a : total p = pair p (step G x) := by
    rw [h.mass, energy, ← h.balance, ← transpose]
  have eq (i : V) :
      p i * step G x i + p i * step (back G) x i + p i * step (back G) p i =
        p i * total x := by
    rw [h.balance,← mul_add,← mul_add,h.orient.partition]
  have s := sum_congr (s₁ := univ) rfl (fun i _ => eq i)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at s
  conv_lhs => lhs; lhs; rw [a]
  rw [transpose G x p,transpose G p p]
  exact s

theorem System.moment_x (h : System G x p b) :
    (1-b) * total x ≤ b * total p + pair p (step G p) := by
  have a := h.average h.nn
  have e : pair x (step (back G) p) = total p := by
    rw [h.balance]; exact h.mass.symm
  rw [e] at a
  linarith [h.mixed]

end Moments
end

namespace Moments

open Arc

abbrev Q3 := Stem → Leaf → Int

/-- Permutations of the first three positions. -/
def swap3 (f : Q3) : Q3 := fun s j =>
  f ⟨s.q,s.p,s.a.flip⟩ ⟨j.r,j.d,j.b⟩

def rot3 (f : Q3) : Q3 := fun s j =>
  f ⟨s.q,j.r,j.d⟩ ⟨s.p,s.a.flip,j.b.flip⟩

def sym3 (f : Q3) : Q3 :=
  let h : Q3 := fun s j => f s j + swap3 f s j
  fun s j => h s j + rot3 h s j + rot3 (rot3 h) s j

def Negative3 (f : Q3) : Prop := ∀ s j, valid3 s j = true → sym3 f s j < 0

end Moments

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

open Arc

variable {G : Graph V}

def eval3 (G : Graph V) (f : Q3) (a b c : Draw V) : ℝ :=
  f (stem G a b) (leaf G a b c)

omit [Fintype V] in
theorem draw_valid3 (o : Oriented G) (nt : ¬Triangle G) (a b c : Draw V) :
    valid3 (stem G a b) (leaf G a b c) = true := edge_ok o nt _ _ _

omit [Fintype V] in
theorem eval_swap3 (o : Oriented G) (f : Q3) (a b c : Draw V) :
    eval3 G (swap3 f) a b c = eval3 G f b a c := by
  simp [eval3,swap3,stem,leaf,edge_flip o]

omit [Fintype V] in
theorem eval_rot3 (o : Oriented G) (f : Q3) (a b c : Draw V) :
    eval3 G (rot3 f) a b c = eval3 G f b c a := by
  simp [eval3,rot3,stem,leaf,edge_flip o]

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

theorem expect_neg {w : Weights V} (hw : 0 ≤ w) (hn : ∃ i, 0 < w i) (x : Weights V)
    (h : ∀ i, x i < 0) : pair w x < 0 := by
  obtain ⟨i,hi⟩ := hn
  exact sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (h j).le)
    ⟨i,mem_univ i,mul_neg_of_pos_of_neg hi (h i)⟩

def avg3 (G : Graph V) (w : Weights (Draw V)) (f : Q3) : ℝ :=
  pair w fun a => pair w fun b => pair w fun c => eval3 G f a b c

variable {G : Graph V} (o : Oriented G) (w : Weights (Draw V))

theorem avg3_add (G : Graph V) (w : Weights (Draw V)) (f g : Q3) :
    avg3 G w (fun s j => f s j + g s j) = avg3 G w f + avg3 G w g := by
  simp only [avg3,eval3,Int.cast_add,expect_add]

include o
theorem avg3_swap (f : Q3) : avg3 G w (swap3 f) = avg3 G w f := by
  unfold avg3
  simp_rw [eval_swap3 o]
  exact interchange w (fun a b => pair w fun c => eval3 G f b a c)

theorem avg3_rot (f : Q3) : avg3 G w (rot3 f) = avg3 G w f := by
  unfold avg3
  simp_rw [eval_rot3 o]
  rw [interchange w (fun a b => pair w fun c => eval3 G f b c a)]
  exact congrArg (pair w) (funext fun b => interchange w (fun a c => eval3 G f b c a))

theorem avg3_sym (f : Q3) : avg3 G w (sym3 f) = 6 * avg3 G w f := by
  simp only [sym3,avg3_add,avg3_rot o,avg3_swap o]
  ring

end Moments
end

noncomputable section
open Finset
namespace Moments

variable {V : Type*} [Fintype V]

theorem avg3_neg {G : Graph V} (o : Oriented G) (nt : ¬Triangle G) {w : Weights (Draw V)}
    (hw : 0 ≤ w) (hn : ∃ i, 0 < w i) {f : Q3} (h : Negative3 f) : avg3 G w f < 0 := by
  have q : avg3 G w (sym3 f) < 0 := by
    apply expect_neg hw hn
    intro a
    apply expect_neg hw hn
    intro b
    apply expect_neg hw hn
    intro c
    unfold eval3
    exact_mod_cast h _ _ (draw_valid3 o nt a b c)
  rw [avg3_sym o] at q
  linarith

end Moments
end

namespace Moments.Sharp
open Arc Fifth

inductive Pin | a | b | c | d
  deriving DecidableEq, Repr

universe u
def four {α : Type u} (a b c d : α) : Pin → α
  | .a => a
  | .b => b
  | .c => c
  | .d => d

structure Root where
  color : Pin → Bool
  arrows : Pin → Pin → Arc

structure Last where
  red : Bool
  links : Pin → Arc

def box (s : Stem) (j l : Leaf) (m : Arc) : Root where
  color := four s.p s.q j.r l.r
  arrows := four (four gap s.a j.b l.b) (four s.a.flip gap j.d l.d)
    (four j.b.flip j.d.flip gap m) (four l.b.flip l.d.flip m.flip gap)

def Last.fromTip (t : Tip) : Last := ⟨t.l.r, four t.l.b t.l.d t.n t.o⟩

inductive Kind
  | xlo | xhi | plo | phi
  | load (i : Pin)
  | bal (i : Pin)
  | cut (i : Pin)
  | rev (i : Pin)
  | cone (rev : Bool) (pins : List Pin) (w : Pin)
  deriving Repr

def aim (r : Bool) := if r then minus else plus

def witness (s : Root) (r : Bool) (p : List Pin) (w : Pin) : Bool :=
  (!r || s.color w) && p.all fun i => decide (i = w) || decide (s.arrows i w = aim r)

def Kind.valid (s : Root) (z : Int) : Kind → Bool
  | .bal _ => true
  | .load i => s.color i || decide (0 ≤ z)
  | .rev i => s.color i && decide (0 ≤ z)
  | .cone r p w => witness s r p w && decide (0 ≤ z)
  | _ => decide (0 ≤ z)

def scale : Int := 33770000
def part : Int := 11404129
def rest : Int := 22365871

def Kind.base (q : Nat) : Kind → Int
  | .xlo => -100000000
  | .xhi => if q ≤ 27000 then 219505000 else 270160000
  | .plo => -84425000
  | .phi => (q : Int) * 3377
  | .load _ => -scale
  | .bal _ => 0
  | .cut _ | .rev _ => -rest
  | .cone r _ _ => if r then -rest else -scale

def coneValue (r : Bool) (p : List Pin) (l : Last) : Int :=
  if l.red = r then
    if p.all (fun i => decide (l.links i = aim r)) then part
    else if p.all (fun i => decide (l.links i ≠ (aim r).flip)) then scale else 0
  else 0

def Kind.extra (l : Last) : Kind → Int
  | .xlo => if l.red then 0 else scale
  | .xhi => if l.red then 0 else -scale
  | .plo => if l.red then scale else 0
  | .phi => if l.red then -scale else 0
  | .load i => if l.red then 0 else if l.links i = plus then scale else 0
  | .bal i => if l.red then (if l.links i = minus then scale else 0)
        else if l.links i = gap then -scale else 0
  | .cut i => if l.red then
        (if l.links i = minus then part else if l.links i = gap then scale else 0) else 0
  | .rev i => if l.red then (if l.links i = minus then scale else 0) else 0
  | .cone r p _ => coneValue r p l

abbrev Lines := List (Kind × Int)

def approved (s : Root) (u : Lines) : Bool :=
  u.all fun e => e.1.valid s e.2

def base (q : Nat) : Lines → Int
  | [] => 0
  | (k,z)::u => z * k.base q + base q u

def more (l : Last) : Lines → Int
  | [] => 0
  | (k,z)::u => z * k.extra l + more l u

end Moments.Sharp

noncomputable section
open Finset
namespace Moments.Sharp
open Arc Fifth

variable {V : Type*} [Fintype V]
def rootAt (G : Graph V) (a : Pin → Draw V) : Root :=
  ⟨fun i => (a i).1,fun i j => edge G (a i).2 (a j).2⟩

def fresh (G : Graph V) (a : Pin → Draw V) (u : Draw V) : Last :=
  ⟨u.1,fun i => edge G (a i).2 u.2⟩

def prior : ℝ := 3377/10000

def target (q : Nat) : ℝ := (q:ℝ)/10000

def Open (G : Graph V) (a : Pin → Draw V) (p : List Pin) (u : V) : Prop :=
  ∀ i ∈ p, G (a i).2 u
def Near (G : Graph V) (a : Pin → Draw V) (p : List Pin) (u : V) : Prop :=
  ¬ Open G a p u ∧ ∀ i ∈ p, ¬ G u (a i).2

variable {G : Graph V} {x y : Weights V}

theorem cone_sum (b : Sparse G prior) (o : Oriented G) (h : ¬Triangle G)
    (a : Pin → Draw V) (p : List Pin) (w : Pin)
    (hx : 0 ≤ x) {d : ℝ} (load : ∀ i, 0 < x i → d ≤ step G x i)
    (hw : d ≤ step G x (a w).2) (e : ∀ i ∈ p, i = w ∨ G (a i).2 (a w).2) :
    d ≤ total (restrict x (Near G a p)) + prior * total (restrict x (Open G a p)) := by
  have blockAll (j : V) (hj : ∀ i ∈ p, (a i).2 = j ∨ G (a i).2 j)
      (k : V) (hk : G j k) : Open G a p k ∨ Near G a p k := by
    by_cases r : Open G a p k
    · exact .inl r
    refine .inr ⟨r,?_⟩
    intro i hi
    rcases hj i hi with r'|s
    · rw [r']
      exact o.asymm hk
    exact fun g => h ⟨_,_,_,s,hk,g⟩
  refine b.cone hx _ _ (fun j _ => load j)
    (fun j hj => blockAll j fun i hi => .inr (hj i hi)) ⟨_,hw,blockAll _ ?_⟩
  intro i hi
  exact (e i hi).imp (fun v => by rw [v]) id

theorem cone_calc (x : Weights V) (a : Pin → Draw V) (p : List Pin)
    (v : V → Int)
    (e : ∀ i, (v i : ℝ) = (part : ℝ) * bit (Open G a p i) +
      (scale : ℝ) * bit (Near G a p i)) :
    (∑ i, x i * (v i : ℝ)) = (scale:ℝ) *
      (total (restrict x (Near G a p)) + prior * total (restrict x (Open G a p))) := by
  simp only [total,restrict,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [e]
  norm_num [part,scale,prior]
  ring

omit [Fintype V] in
theorem cone_eval (G : Graph V) (a : Pin → Draw V) (p : List Pin)
    (l : Last) (r : Bool) (v : V) (hl : l.red = r)
    (he : ∀ i, l.links i = aim r ↔ G (a i).2 v)
    (hn : ∀ i, l.links i = (aim r).flip ↔ G v (a i).2) :
    (coneValue r p l : ℝ) = (part : ℝ) * bit (Open G a p v) +
      (scale : ℝ) * bit (Near G a p v) := by
  have u : (p.all (fun i => decide (l.links i = aim r))) = true ↔ Open G a p v := by
    simp only [List.all_eq_true,decide_eq_true_eq,he,Open]
  have s : (p.all (fun i => decide (l.links i ≠ (aim r).flip))) = true ↔
      ∀ i ∈ p, ¬ G v (a i).2 := by
    simp only [List.all_eq_true,decide_eq_true_eq,ne_eq,hn]
  unfold coneValue
  rw [ite_eq_left hl]
  by_cases h : Open G a p v
  · rw [ite_eq_left (u.mpr h),bit_of_true h,bit_of_false (show ¬Near G a p v from fun z => z.1 h)]
    ring
  rw [ite_eq_right (mt u.mp h),bit_of_false h]
  split
  · rename_i g
    rw [bit_of_true (show Near G a p v from ⟨h,s.mp g⟩)]
    ring
  · rename_i g
    rw [bit_of_false (show ¬Near G a p v from fun z => g (s.mpr z.2))]
    simp

def earned (G : Graph V) (x y : Weights V) (a : Pin → Draw V) (q : Nat) (k : Kind) : ℝ :=
  k.base q + pair (mass x y) fun v => (k.extra (fresh G a v) : ℝ)

omit [Fintype V] in
theorem redPos {a : Draw V} (hp : 0 < mass x y a) (hc : a.1 = true) : 0 < y a.2 := by
  simpa [mass,hc] using hp

theorem cone_positive (h : System G x y prior) (a : Pin → Draw V)
    (ha : ∀ i, 0 < mass x y (a i)) (q : Nat) (r : Bool) (p : List Pin) (w : Pin)
    (e : witness (rootAt G a) r p w = true) :
    0 ≤ earned G x y a q (.cone r p w) := by
  rw [earned, split_types]
  cases r
  · simp [witness,rootAt,aim] at e
    have z := cone_sum h.forward h.orient h.free a p w h.nn
      (fun i _ => h.load i) (h.load (a w).2) (fun i hi =>
        (e i hi).imp_right (fun b => edge_plus.mp b))
    have hh := cone_calc (G := G) x a p
      (fun i => coneValue false p (fresh G a (false,i))) (fun i =>
        cone_eval G a p _ false i rfl (fun _ => edge_plus) (fun _ => edge_minus h.orient))
    have zero (i : V) : coneValue false p (fresh G a (true,i)) = 0 := rfl
    simp only [Kind.base,Kind.extra,zero,hh,Int.cast_zero,mul_zero,sum_const_zero,add_zero]
    norm_num [scale]
    linarith only [z]
  · simp [witness,rootAt,aim] at e
    have z := cone_sum h.reverse h.orient.reverse (mt Triangle.reverse h.free)
      a p w h.nonneg h.reverse_load (h.reverse_load _ (redPos (ha w) e.1)) (fun i hi =>
        (e.2 i hi).imp_right (fun b => (edge_minus h.orient).mp b))
    have hh := cone_calc (G := back G) y a p
      (fun i => coneValue true p (fresh G a (true,i))) (fun i =>
        cone_eval (back G) a p _ true i rfl (fun _ => edge_minus h.orient)
          (fun _ => edge_plus))
    have zero (i : V) : coneValue true p (fresh G a (false,i)) = 0 := rfl
    simp only [Kind.base,Kind.extra,zero,hh,Int.cast_zero,mul_zero,sum_const_zero,zero_add]
    norm_num [scale,rest]
    unfold prior at z ⊢
    linarith only [z]

end Moments.Sharp
end

noncomputable section
open Finset
namespace Moments.Sharp
open Arc Fifth

variable {V : Type} [Fintype V] {G : Graph V} {x y : Weights V} {q : Nat}

structure Test (G : Graph V) (x y : Weights V) (q : Nat) : Prop extends System G x y prior where
  low : 5/2 ≤ total y
  high : total y ≤ target q
  xlow : 1 ≤ prior * total x
  xhigh : total x ≤ if q ≤ 27000 then 13/2 else 8

theorem prepare [Nonempty V] (h : System G x y prior)
    (limit : total y ≤ target q) (hq : q ≤ 29000) : Test G x y q := by
  have low : 5/2 ≤ total y := by
    rw [h.mass]
    simpa using Weighted.bound h.orient h.free h.nn zero_le_one h.load
  refine ⟨h,low,limit,h.x_lower,?_⟩
  have a := h.moment_p
  have d := h.moment_x
  unfold prior at a d
  unfold target at limit
  split
  · rename_i e
    have b : (q:ℝ) ≤ 27000 := by exact_mod_cast e
    have u : total y ≤ 27/10 := by linarith
    have v := mul_le_mul u (show total y - (1 - 3377/10000) ≤ 27/10 - (1 - 3377/10000)
      by linarith) (by linarith) (by norm_num)
    linarith only [a,d,u,v]
  · have b : (q:ℝ) ≤ 29000 := by exact_mod_cast hq
    have u : total y ≤ 29/10 := by linarith
    have v := mul_le_mul u (show total y - (1 - 3377/10000) ≤ 29/10 - (1 - 3377/10000)
      by linarith) (by linarith) (by norm_num)
    linarith only [a,d,u,v]

theorem arcIntegral (w : Weights V) (D : Graph V) (z : Int) (i : V) :
    (∑ j, w j * ((z:ℝ) * bit (D i j))) = (z:ℝ) * step D w i :=
  (expect_const w (fun j => bit (D i j)) _).trans (congrArg _ (expectBit w D i))

theorem loadEarn (G : Graph V) (x y : Weights V) (a : Pin → Draw V) (q : Nat) (i : Pin) :
    earned G x y a q (.load i) = (scale:ℝ) * (step G x (a i).2 - 1) := by
  rw [earned,split_types]
  have h (v : V) : (((Kind.load i).extra (fresh G a (false,v))) : ℝ) =
      (scale:ℝ)*bit (G (a i).2 v) := by
    rw [← edge_plus (G := G) (i := (a i).2) (j := v)]
    cases he : edge G (a i).2 v <;> simp [bit,Kind.extra,fresh,he]
  simp only [h,arcIntegral]
  have zero (v : V) : (Kind.load i).extra (fresh G a (true,v)) = 0 := rfl
  simp [zero,Kind.base,mul_sub]
  ring

theorem balEarn (o : Oriented G) (x y : Weights V) (a : Pin → Draw V) (q : Nat) (i : Pin) :
    earned G x y a q (.bal i) =
      (scale:ℝ) * (step (back G) y (a i).2 - step (blank G) x (a i).2) := by
  rw [earned,split_types]
  have h (v : V) : (((Kind.bal i).extra (fresh G a (false,v))) : ℝ) =
      ((-scale:Int):ℝ)*bit (blank G (a i).2 v) := by
    rw [← edge_gap (G := G) (i := (a i).2) (j := v)]
    cases he : edge G (a i).2 v <;> simp [bit,Kind.extra,fresh,he]
  have g (v : V) : (((Kind.bal i).extra (fresh G a (true,v))) : ℝ) =
      (scale:ℝ)*bit (back G (a i).2 v) := by
    unfold back
    rw [← edge_minus o (i := (a i).2) (j := v)]
    cases he : edge G (a i).2 v <;> simp [bit,Kind.extra,fresh,he]
  simp only [h,g,arcIntegral,Kind.base,Int.cast_zero]
  rw [Int.cast_neg]
  ring

theorem revEarn (o : Oriented G) (x y : Weights V) (a : Pin → Draw V) (q : Nat) (i : Pin) :
    earned G x y a q (.rev i) = (scale:ℝ) * step (back G) y (a i).2 - rest := by
  rw [earned,split_types]
  have g (v : V) : (((Kind.rev i).extra (fresh G a (true,v))) : ℝ) =
      (scale:ℝ)*bit (back G (a i).2 v) := by
    unfold back
    rw [← edge_minus o (i := (a i).2) (j := v)]
    cases he : edge G (a i).2 v <;> simp [bit,Kind.extra,fresh,he]
  have zero (v : V) : (Kind.rev i).extra (fresh G a (false,v)) = 0 := rfl
  simp [g,zero,arcIntegral,Kind.base,sub_eq_add_neg,add_comm]

theorem cutEarn (o : Oriented G) (x y : Weights V) (a : Pin → Draw V) (q : Nat) (i : Pin) :
    earned G x y a q (.cut i) = (scale:ℝ) * step (blank G) y (a i).2 +
      (part:ℝ)*step (back G) y (a i).2 - rest := by
  rw [earned,split_types]
  have g (v : V) : (((Kind.cut i).extra (fresh G a (true,v))) : ℝ) =
      (scale:ℝ)*bit (blank G (a i).2 v) + (part:ℝ)*bit (back G (a i).2 v) := by
    unfold back
    rw [← edge_minus o (i := (a i).2) (j := v),
      ← edge_gap (G := G) (i := (a i).2) (j := v)]
    cases he : edge G (a i).2 v <;> simp [bit,Kind.extra,fresh,he]
  have zero (v : V) : (Kind.cut i).extra (fresh G a (false,v)) = 0 := rfl
  simp only [g,mul_add,sum_add_distrib,arcIntegral,zero,Kind.base,Int.cast_zero,Int.cast_neg,
    mul_zero,sum_const_zero]
  ring

theorem constantEarn (x y : Weights V) (f : Draw V → Int)
    (r s : Int) (hr : ∀ i, f (false,i) = r) (hs : ∀ i, f (true,i) = s) :
    pair (mass x y) (fun v => (f v : ℝ)) = (r : ℝ) * total x + (s : ℝ) * total y := by
  rw [split_types]
  simp only [hr,hs,← sum_mul]
  unfold total
  ring

theorem single (h : Test G x y q) (a : Pin → Draw V) (ha : ∀ i, 0 < mass x y (a i))
    (k : Kind) (z : Int) (e : k.valid (rootAt G a) z = true) :
    0 ≤ (z:ℝ) * earned G x y a q k := by
  have ok : 0 ≤ z → 0 ≤ earned G x y a q k → 0 ≤ (z:ℝ)*earned G x y a q k :=
    fun t => mul_nonneg (by exact_mod_cast t : (0:ℝ) ≤ z)
  cases k with
  | xlo =>
    apply ok (of_decide_eq_true e)
    rw [earned,constantEarn x y (fun v => Kind.extra (fresh G a v) .xlo)
      scale 0 (fun _ => rfl) (fun _ => rfl)]
    have t := h.xlow
    norm_num [Kind.base,scale,prior] at t ⊢
    linarith
  | xhi =>
    apply ok (of_decide_eq_true e)
    rw [earned,constantEarn x y (fun v => Kind.extra (fresh G a v) .xhi)
      (-scale) 0 (fun _ => rfl) (fun _ => rfl)]
    have t := h.xhigh
    by_cases m : q ≤ 27000 <;> norm_num [Kind.base,scale,m] at t ⊢ <;> linarith
  | plo =>
    apply ok (of_decide_eq_true e)
    rw [earned,constantEarn x y (fun v => Kind.extra (fresh G a v) .plo)
      0 scale (fun _ => rfl) (fun _ => rfl)]
    norm_num [Kind.base,scale]
    linarith [h.low]
  | phi =>
    apply ok (of_decide_eq_true e)
    rw [earned,constantEarn x y (fun v => Kind.extra (fresh G a v) .phi)
      0 (-scale) (fun _ => rfl) (fun _ => rfl)]
    have t := h.high
    norm_num [target,Kind.base,scale] at t ⊢
    linarith
  | bal i =>
    rw [balEarn h.orient,h.balance,sub_self,mul_zero,mul_zero]
  | load i =>
    simp only [Kind.valid,Bool.or_eq_true,decide_eq_true_eq] at e
    rcases e with u|v
    · rw [loadEarn,h.support _ (redPos (ha i) u),sub_self,mul_zero,mul_zero]
    · apply ok v
      rw [loadEarn]
      exact mul_nonneg (by norm_num [scale]) (sub_nonneg.mpr (h.load _))
  | rev i =>
    simp only [Kind.valid,Bool.and_eq_true,decide_eq_true_eq] at e
    apply ok e.2
    rw [revEarn h.orient]
    have g := h.toSystem.reverse_load _ (redPos (ha i) e.1)
    norm_num [scale,rest,prior] at g ⊢
    linarith
  | cut i =>
    apply ok (of_decide_eq_true e)
    rw [cutEarn h.orient]
    have g := h.toSystem.reverse_bound (a i).2
    norm_num [scale,rest,part,prior] at g ⊢
    linarith
  | cone r p w =>
    simp only [Kind.valid,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ok e.2 (cone_positive h.toSystem a ha q r p w e.1)

theorem group (h : Test G x y q) (a : Pin → Draw V) (ha : ∀ i, 0 < mass x y (a i))
    (L : Lines) (e : approved (rootAt G a) L = true) :
    0 ≤ (base q L : ℝ) + pair (mass x y) (fun u => (more (fresh G a u) L : ℝ)) := by
  induction L with
  | nil => simp [base,more,pair]
  | cons l L ih =>
    rcases l with ⟨k,z⟩
    simp only [approved,List.all_cons,Bool.and_eq_true] at e
    have b := single h a ha k z e.1
    simp only [base,more,Int.cast_add,Int.cast_mul,expect_add,expect_const]
    unfold earned at b
    rw [add_add_add_comm, ← mul_add]
    exact add_nonneg b (ih e.2)


end Moments.Sharp
end

namespace Moments.Sharp.Digits
abbrev Rows := List (Nat → Int)
abbrev Gram := Nat → Nat → Int

def dot (i j : Nat) : Rows → Int
  | [] => 0
  | r :: t => r i * r j + dot i j t

/-- The base is 2^96. Entries in the original rows are translated by 2^42.
    Dot products are translated by 2^95. -/
def base : Nat := 79228162514264337593543950336
def bias : Int := 4398046511104
def margin : Int := 39614081257132168796771975168

def high (r j : Nat) : Nat := r >>> (96 * j)
def lane (r j : Nat) : Nat := high r j % base
def value (r j : Nat) : Int := (lane r j : Int) - bias
def rep : Nat → Nat
  | 0 => 0
  | k+1 => 1 + base * rep k

def cross (i j n : Nat) : List Nat → Int
  | [] => 0
  | r :: rs => value r i * ((high r j : Int) - bias * rep (n - j)) + cross i j n rs

def inner (i j n : Nat) (rs : List Nat) : Int :=
  margin * rep (n - j) + cross i j n rs

def whole (i : Nat) (R : Nat) : List Nat → Int
  | [] => 0
  | r :: rs => value r i * ((r : Int) - bias * R) + whole i R rs

def soundRow (r : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (lane r k < 8796093022208) && soundRow r k

def checkCols (rs : List Nat) (R : Nat) (out : Nat → Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide ((out k : Int) = margin * R + whole k R rs) && checkCols rs R out k

def checked (n : Nat) (rs : List Nat) (out : Nat → Nat) : Bool :=
  decide (rs.length ≤ 512) && rs.all (fun r => soundRow r n) &&
    checkCols rs (rep n) out n

theorem step (r j : Nat) : (high r j : Int) = lane r j + (base : Int) * high r (j+1) := by
  have e : high r (j+1) = high r j / base := by
    unfold high
    rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (r >>> _)]
    rfl
  rw [e]
  exact_mod_cast (Nat.mod_add_div (high r j) base).symm

theorem rep_step {j n : Nat} (h : j < n) :
    (rep (n-j) : Int) = 1 + (base : Int) * rep (n-(j+1)) := by
  rw [show n-j = n-(j+1)+1 by omega,rep]
  push_cast
  rfl

theorem cross_step (i j n : Nat) (hj : j < n) (rs : List Nat) :
    cross i j n rs = dot i j (rs.map value) + (base : Int) * cross i (j+1) n rs := by
  induction rs with
  | nil => simp [cross,dot]
  | cons r rs ih =>
    rw [cross,cross,List.map_cons,dot,ih,step r j,rep_step hj]
    unfold value
    ring

theorem inner_step (i j n : Nat) (hj : j < n) (rs : List Nat) :
    inner i j n rs = margin + dot i j (rs.map value) + (base : Int) * inner i (j+1) n rs := by
  unfold inner
  rw [cross_step _ _ _ hj,rep_step hj]
  ring

theorem start (i n : Nat) (rs : List Nat) :
    inner i 0 n rs = margin * rep n + whole i (rep n) rs := by
  unfold inner
  rw [Nat.sub_zero]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [cross,whole,ih,Nat.sub_zero]
    simp [high]

theorem bound {r n : Nat} (ok : soundRow r n = true) (j : Nat) (hj : j < n) :
    |value r j| ≤ bias := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [soundRow,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with e|rfl
    · exact ih ok.2 e
    unfold value bias
    rw [abs_le]
    omega

theorem estimate {n : Nat} {rs : List Nat}
    (ok : rs.all (fun r => soundRow r n) = true)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    |dot i j (rs.map value)| ≤ rs.length * (bias * bias) := by
  induction rs with
  | nil => simp [dot]
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,dot,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (bias * bias))]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih ok.2))
    rw [abs_mul]
    exact mul_le_mul (bound ok.1 i hi) (bound ok.1 j hj) (abs_nonneg _) (by decide)


variable {rs : List Nat} {n : Nat} {out : Nat → Nat}

theorem tight (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j < n) :
    0 ≤ margin + dot i j (rs.map value) ∧ margin + dot i j (rs.map value) < (base : Int) := by
  rw [checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := estimate ok.1.2 hi hj
  have z : (rs.length : Int) ≤ 512 := by exact_mod_cast ok.1.1
  rw [abs_le] at a
  unfold margin base
  unfold bias at a
  omega

theorem colValid {R : Nat} (ok : checkCols rs R out n = true) {i : Nat} (hi : i < n) :
    (out i : Int) = margin * R + whole i R rs := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkCols,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
    · exact ih ok.2 e
    exact ok.1

theorem exactHigh (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j ≤ n) :
    (high (out i) j : Int) = inner i j n rs := by
  induction j with
  | zero =>
    rw [checked,Bool.and_eq_true] at ok
    simpa [high,start] using colValid ok.2 hi
  | succ j ih =>
    have pos : j < n := hj
    have prev := ih pos.le
    rw [inner_step i j n pos rs] at prev
    have next : high (out i) (j+1) = high (out i) j / base := by
      unfold high
      rw [Nat.mul_succ,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow (out i >>> _)]
      rfl
    have h := tight ok hi pos
    rw [next,Int.natCast_ediv,prev,Int.add_mul_ediv_left _ _ (by decide : (base:Int) ≠ 0),
      Int.ediv_eq_zero_of_lt h.1 h.2,zero_add]

def gram (out : Nat → Nat) (i j : Nat) : Int := (lane (out i) j : Int) - margin

theorem read (ok : checked n rs out = true) {i j : Nat} (hi : i < n) (hj : j < n) :
    gram out i j = dot i j (rs.map value) := by
  have q := step (out i) j
  rw [exactHigh ok hi hj.le,exactHigh ok hi (show j+1 ≤ n from hj),inner_step i j n hj] at q
  unfold gram
  omega

structure Square (n : Nat) where
  rows : Rows
  mat : Gram
  correct : ∀ i j, i < n → j < n → mat i j = dot i j rows

def make (n : Nat) (rs : List Nat) (out : Nat → Nat) (ok : checked n rs out = true) :
    Square n := ⟨rs.map value, gram out, fun _ _ hi hj => read ok hi hj⟩


def empty (n : Nat) : Square n := ⟨[], fun _ _ => 0, fun _ _ _ _ => rfl⟩



def get {n : Nat} (s : Square n) (i j : Nat) : Int :=
  if i < n ∧ j < n then s.mat i j else dot i j s.rows

theorem get_eq {n : Nat} (s : Square n) (i j : Nat) :
    get s i j = dot i j s.rows := by
  unfold get
  split
  · rename_i h
    exact s.correct _ _ h.1 h.2
  rfl

end Moments.Sharp.Digits

namespace Moments.Sharp
open Arc Fifth

open Digits (Square get)

def bitIndex : Bool → Nat | false => 0 | true => 1
def arcIndex : Arc → Nat | gap => 0 | plus => 1 | minus => 2

def solo (a : Bool) : Nat := 1 + bitIndex a
def two (s : Stem) : Nat := 3 + bitIndex s.p + 2 * bitIndex s.q + 4 * arcIndex s.a
def line (p : Bool) (a : Arc) : Nat := solo p + 2 * arcIndex a
def leafIndex (j : Leaf) : Nat := line j.r j.b + 6 * arcIndex j.d
def endIndex (j : Leaf) (m : Arc) : Nat := leafIndex j + 18 * arcIndex m

structure Plan where
  q : Nat
  low : Nat
  high : Nat
  l₁ : Bool → Lines
  l₂ : Stem → Lines
  l₃ : Stem → Leaf → Lines
  l₄ : Frame → Lines
  s₀ : Square 15
  s₁ : Bool → Square 7
  s₂ : Stem → Square 19
  s₃ : Stem → Leaf → Square 55

def pack₁ (p : Bool) : Root := box ⟨p,p,gap⟩ ⟨p,gap,gap⟩ ⟨p,gap,gap⟩ gap
def pack₂ (s : Stem) : Root := box s ⟨s.p,gap,s.a.flip⟩ ⟨s.p,gap,s.a.flip⟩ gap
def pack₃ (s : Stem) (j : Leaf) : Root := box s j ⟨s.p,gap,s.a.flip⟩ j.b.flip
def pack₄ (r : Frame) : Root := box r.s r.j r.k r.m

def next₁ (s : Stem) : Last := ⟨s.q, four s.a s.a s.a s.a⟩
def next₂ (j : Leaf) : Last := ⟨j.r, four j.b j.d j.b j.b⟩
def next₃ (k : Leaf) (m : Arc) : Last := ⟨k.r, four k.b k.d m k.b⟩

def bias0 (D : Plan) : Int :=
  -100000000 * (D.low : Int) + (D.q : Int) * 3377 * D.high

def bias1 (D : Plan) (p : Bool) : Int :=
  if p then -scale * (D.high : Int) else scale * (D.low : Int)

def zero (D : Plan) : Int := bias0 D + scale * get D.s₀ 0 0

def one (D : Plan) (p : Bool) : Int :=
  bias1 D p + base D.q (D.l₁ p) +
  scale * (2 * get D.s₀ 0 (solo p)) + scale * get (D.s₁ p) 0 0

def second (D : Plan) (s : Stem) : Int :=
  more (next₁ s) (D.l₁ s.p) + base D.q (D.l₂ s) +
  scale * (get D.s₀ (solo s.p) (solo s.q) + 2 * get D.s₀ 0 (two s)) +
  scale * (2 * get (D.s₁ s.p) 0 (line s.q s.a)) + scale * get (D.s₂ s) 0 0

def third (D : Plan) : Q3 := fun s j =>
  more (next₂ j) (D.l₂ s) + base D.q (D.l₃ s j) +
  scale * (2 * get D.s₀ (solo s.p) (two ⟨s.q,j.r,j.d⟩)) +
  scale * get (D.s₁ s.p) (line s.q s.a) (line j.r j.b) +
  scale * (2 * get (D.s₂ s) 0 (leafIndex j)) + scale * get (D.s₃ s j) 0 0

def fourth (D : Plan) : Q4 := fun s j k m =>
  more (next₃ k m) (D.l₃ s j) + base D.q (D.l₄ ⟨s,j,k,m⟩) +
  scale * get D.s₀ (two s) (two ⟨j.r,k.r,m⟩) +
  scale * get (D.s₂ s) (leafIndex j) (leafIndex k) +
  scale * (2 * get (D.s₃ s j) 0 (endIndex k m))

def fifth (D : Plan) : Score := fun v =>
  more (.fromTip v.t) (D.l₄ v.r) +
  scale * get (D.s₃ v.r.s v.r.j) (endIndex v.r.k v.r.m) (endIndex v.t.l v.t.n)

structure Sound (D : Plan) : Prop where
  limit : D.q ≤ 29000
  ok₁ : ∀ p, approved (pack₁ p) (D.l₁ p) = true
  ok₂ : ∀ s, approved (pack₂ s) (D.l₂ s) = true
  ok₃ : ∀ s j, approved (pack₃ s j) (D.l₃ s j) = true
  ok₄ : ∀ r, approved (pack₄ r) (D.l₄ r) = true

structure NegativePlan (D : Plan) : Prop where
  const : zero D < 0
  one : ∀ p, Sharp.one D p ≤ 0
  two : ∀ s, second D s + second D ⟨s.q,s.p,s.a.flip⟩ ≤ 0
  three : Negative3 (third D)
  four : Negative4 (fourth D)
  five : Negative (fifth D)

end Moments.Sharp

noncomputable section
open Finset
namespace Moments.Sharp
open Arc Fifth

open Digits
variable {T : Type} [Fintype T] {k : Nat}

theorem pairRight (x f : Weights T) (u : ℝ) :
    pair x (fun i => f i * u) = pair x f * u := by
  unfold pair
  simp only [sum_mul,mul_assoc]

theorem weightedProduct (w : Weights T) (f g : T → ℝ) :
    pair w (fun i => pair w fun j => f i * g j) = pair w f * pair w g := by
  simp only [expect_const,pairRight]

theorem sumSq (w : Weights T) (f : T → Nat) (r : Rows) :
    0 ≤ (dot 0 0 r : ℝ) +
       pair w (fun i => 2 * (dot 0 (f i) r : ℝ)) +
       pair w (fun i => pair w fun j => (dot (f i) (f j) r : ℝ)) := by
  induction r with
  | nil => simp [dot,pair]
  | cons a r ih =>
    have e : pair w (fun i => pair w fun j => (a (f i) : ℝ) * a (f j)) =
        pair w (fun i => (a (f i) : ℝ)) ^ 2 := by rw [weightedProduct,sq]
    simp only [dot,Int.cast_add,Int.cast_mul,mul_add,expect_add,expect_const] at ih ⊢
    rw [pairRight]
    have n := sq_nonneg ((a 0 : ℝ) + pair w fun i => (a (f i):ℝ))
    linarith only [ih,n]

theorem pairSq (w : Weights T) (f : T → Nat) (g : T → T → Nat) (r : Rows) :
    0 ≤ (dot 0 0 r : ℝ) +
       pair w (fun i => 2 * (dot 0 (f i) r : ℝ)) +
       pair w (fun i => pair w fun j => (dot (f i) (f j) r : ℝ) +
         2 * (dot 0 (g i j) r : ℝ)) +
       pair w (fun i => pair w fun j => pair w fun l => 2 * (dot (f i) (g j l) r : ℝ)) +
       pair w (fun i => pair w fun j => pair w fun l => pair w fun m =>
         (dot (g i j) (g l m) r : ℝ)) := by
  induction r with
  | nil => simp [dot,pair]
  | cons a r ih =>
    simp only [dot,Int.cast_add,Int.cast_mul,mul_add,expect_add,expect_const,pairRight] at ih ⊢
    have n := sq_nonneg ((a 0 : ℝ) + (pair w fun i => (a (f i):ℝ)) +
      pair w fun i => pair w fun j => (a (g i j):ℝ))
    linarith only [ih,n]

theorem single_block (w : Weights T) (f : T → Nat) (s : Square k) :
    0 ≤ ((scale * get s 0 0: Int) : ℝ) +
       pair w (fun i => ((scale * (2 * get s 0 (f i)) : Int) : ℝ)) +
       pair w (fun i => pair w fun j => ((scale * get s (f i) (f j) : Int) : ℝ)) := by
  have h := mul_nonneg (show (0:ℝ) ≤ scale by norm_num [scale]) (sumSq w f s.rows)
  simp only [get_eq,Int.cast_mul,Int.cast_ofNat,expect_const,mul_add] at h ⊢
  exact h

theorem double_block (w : Weights T) (f : T → Nat) (g : T → T → Nat) (s : Square k) :
    0 ≤ ((scale * get s 0 0: Int) : ℝ) +
      pair w (fun i => ((scale * (2 * get s 0 (f i)) : Int) : ℝ)) +
      pair w (fun i => pair w fun j => ((scale * (get s (f i) (f j) +
         2 * get s 0 (g i j)) : Int) : ℝ)) +
      pair w (fun i => pair w fun j => pair w fun l =>
        ((scale * (2 * get s (f i) (g j l)) : Int) : ℝ)) +
      pair w (fun i => pair w fun j => pair w fun l => pair w fun m =>
        ((scale * get s (g i j) (g l m) : Int) : ℝ)) := by
  have h := mul_nonneg (show (0:ℝ) ≤ scale by norm_num [scale]) (pairSq w f g s.rows)
  simp only [get_eq,Int.cast_mul,Int.cast_add,Int.cast_ofNat,expect_const,expect_add,mul_add] at h ⊢
  exact h

end Moments.Sharp
end

noncomputable section
open Finset
namespace Moments.Sharp
open Arc Fifth

variable {V : Type} [Fintype V] {G : Graph V} {x y : Weights V}
variable {D : Plan}

omit [Fintype V] in
theorem selfGap (o : Oriented G) (v : V) : edge G v v = gap :=
  edge_gap.mpr ⟨fun e => o.asymm e e,fun e => o.asymm e e⟩

omit [Fintype V] in
theorem boxAt (o : Oriented G) (a b c d : Draw V) :
    rootAt G (four a b c d) = pack₄ (frame G a b c d) := by
  have h : (rootAt G (four a b c d)).arrows = (pack₄ (frame G a b c d)).arrows := by
    funext i j
    cases i <;> cases j <;>
      simp [rootAt,pack₄,frame,box,four,stem,leaf,edge_flip o,selfGap o]
  have hc : (rootAt G (four a b c d)).color = (pack₄ (frame G a b c d)).color := by
    funext i
    cases i <;> rfl
  exact congr (congrArg Root.mk hc) h

omit [Fintype V] in
theorem boxAt₁ (o : Oriented G) (a : Draw V) :
    rootAt G (four a a a a) = pack₁ a.1 := by
  rw [boxAt o]
  simp [pack₄,frame,stem,leaf,selfGap o,pack₁]

omit [Fintype V] in
theorem boxAt₂ (o : Oriented G) (a b : Draw V) :
    rootAt G (four a b a a) = pack₂ (stem G a b) := by
  rw [boxAt o]
  simp [pack₄,frame,stem,leaf,selfGap o,pack₂,edge_flip o]

omit [Fintype V] in
theorem boxAt₃ (o : Oriented G) (a b c : Draw V) :
    rootAt G (four a b c a) = pack₃ (stem G a b) (leaf G a b c) := by
  rw [boxAt o]
  simp [pack₄,frame,stem,leaf,selfGap o,pack₃,edge_flip o]

omit [Fintype V] in
theorem nextAt (G : Graph V) (a b c d t : Draw V) :
    fresh G (four a b c d) t = Last.fromTip (word G a b c d t).t := by
  unfold fresh Last.fromTip
  congr 1
  funext i
  cases i <;> rfl

omit [Fintype V] in
theorem nextAt₁ (G : Graph V) (a t : Draw V) :
    fresh G (four a a a a) t = next₁ (stem G a t) := by
  rw [nextAt]
  rfl

omit [Fintype V] in
theorem nextAt₂ (G : Graph V) (a b t : Draw V) :
    fresh G (four a b a a) t = next₂ (leaf G a b t) := by
  rw [nextAt]
  rfl

omit [Fintype V] in
theorem nextAt₃ (G : Graph V) (a b c t : Draw V) :
    fresh G (four a b c a) t = next₃ (leaf G a b t) (edge G c.2 t.2) := by
  rw [nextAt]
  rfl

variable (h : Test G x y D.q) (v : Sound D)

theorem initial (h : Test G x y D.q) : 0 ≤ (bias0 D:ℝ) +
    pair (mass x y) (fun a => (bias1 D a.1:ℝ)) := by
  rw [constantEarn x y (fun a => bias1 D a.1) (scale * D.low) (-scale * D.high)
    (fun _ => rfl) (fun _ => rfl)]
  have a := h.xlow
  have b := h.high
  unfold prior at a
  unfold target at b
  have u := mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) D.low)
  have t := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) D.high)
  norm_num [bias0,scale]
  linarith only [u,t]

theorem positive₁ (h : Test G x y D.q) (v : Sound D) :
    0 ≤ pair (mass x y) (fun a => (base D.q (D.l₁ a.1) : ℝ)) +
      pair (mass x y) (fun a => pair (mass x y) (fun t => (more (next₁ (stem G a t)) (D.l₁ a.1) : ℝ))) := by
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro a ha
  have e : approved (rootAt G (four a a a a)) (D.l₁ a.1) = true := by
    rw [boxAt₁ h.orient]
    exact v.ok₁ a.1
  have a₁ := group h (four a a a a) (by intro i; cases i <;> first | exact ha) _ e
  simp_rw [nextAt₁] at a₁
  exact a₁

theorem positive₂ (h : Test G x y D.q) (v : Sound D) :
    0 ≤ pair (mass x y) (fun a => pair (mass x y) (fun b => (base D.q (D.l₂ (stem G a b)) : ℝ))) +
      pair (mass x y) (fun a => pair (mass x y) (fun b => pair (mass x y) (fun t => (more (next₂ (leaf G a b t)) (D.l₂ (stem G a b)) : ℝ)))) := by
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro a ha
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro b hb
  have e : approved (rootAt G (four a b a a)) (D.l₂ (stem G a b)) = true := by
    rw [boxAt₂ h.orient]
    exact v.ok₂ (stem G a b)
  have a₁ := group h (four a b a a) (by intro i; cases i <;> first | exact ha | exact hb) _ e
  simp_rw [nextAt₂] at a₁
  exact a₁

theorem positive₃ (h : Test G x y D.q) (v : Sound D) :
    0 ≤ pair (mass x y) (fun a => pair (mass x y) (fun b => pair (mass x y) (fun c => (base D.q (D.l₃ (stem G a b) (leaf G a b c)) : ℝ)))) +
      pair (mass x y) (fun a => pair (mass x y) (fun b => pair (mass x y) (fun c => pair (mass x y) (fun t => (more (next₃ (leaf G a b t) (edge G c.2 t.2)) (D.l₃ (stem G a b) (leaf G a b c)) : ℝ))))) := by
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro a ha
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro b hb
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro c hc
  have e : approved (rootAt G (four a b c a)) (D.l₃ (stem G a b) (leaf G a b c)) = true := by
    rw [boxAt₃ h.orient]
    exact v.ok₃ (stem G a b) (leaf G a b c)
  have a₁ := group h (four a b c a) (by intro i; cases i <;> first | exact ha | exact hb | exact hc) _ e
  simp_rw [nextAt₃] at a₁
  exact a₁

theorem positive₄ (h : Test G x y D.q) (v : Sound D) :
    0 ≤ pair (mass x y) (fun a => pair (mass x y) (fun b => pair (mass x y) (fun c => pair (mass x y) (fun d => (base D.q (D.l₄ (frame G a b c d)) : ℝ))))) +
      pair (mass x y) (fun a => pair (mass x y) (fun b => pair (mass x y) (fun c => pair (mass x y) (fun d => pair (mass x y) (fun t => (more (.fromTip (word G a b c d t).t) (D.l₄ (frame G a b c d)) : ℝ)))))) := by
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro a ha
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro b hb
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro c hc
  rw [← expect_add]
  apply expect_ge (mass_nn h.nn h.nonneg)
  intro d hd
  have e : approved (rootAt G (four a b c d)) (D.l₄ (frame G a b c d)) = true := by
    rw [boxAt h.orient]
    exact v.ok₄ (frame G a b c d)
  have a₁ := group h (four a b c d) (by intro i; cases i <;> first | exact ha | exact hb | exact hc | exact hd) _ e
  simp_rw [nextAt] at a₁
  exact a₁

end Moments.Sharp
end

noncomputable section
open Finset
namespace Moments.Sharp
open Arc Fifth

variable {V : Type} [Fintype V] {G : Graph V} {x y : Weights V}
variable {D : Plan}

def firstSum (w : Weights (Draw V)) (f : Bool → Int) : ℝ :=
  pair w (fun a => f a.1)
def secondSum (G : Graph V) (w : Weights (Draw V)) (f : Stem → Int) : ℝ :=
  pair w (fun a => pair w fun b => f (stem G a b))

def tally (G : Graph V) (w : Weights (Draw V)) (D : Plan) : ℝ :=
  zero D + firstSum w (one D) + secondSum G w (second D) +
    avg3 G w (third D) + avg4 G w (fourth D) + avg G w (fifth D)

theorem liftReal {w f : Weights V} (hw : 0 ≤ w) (h : ∀ i, 0 ≤ f i) :
    0 ≤ pair w f := pair_nonneg hw h

set_option maxHeartbeats 1600000 in
theorem nonnegative (h : Test G x y D.q) (v : Sound D) : 0 ≤ tally G (mass x y) D := by
  have hw := mass_nn h.nn h.nonneg
  have l₀ := initial h
  have l₁ := positive₁ h v
  have l₂ := positive₂ h v
  have l₃ := positive₃ h v
  have l₄ := positive₄ h v
  have s₀ := double_block (mass x y) (fun a => solo a.1) (fun a b => two (stem G a b)) D.s₀
  have s₁ := liftReal hw fun a => single_block (mass x y)
    (fun b => line b.1 (edge G a.2 b.2)) (D.s₁ a.1)
  have s₂ := liftReal hw fun a => liftReal hw fun b => single_block (mass x y)
    (fun c => leafIndex (leaf G a b c)) (D.s₂ (stem G a b))
  have s₃ := liftReal hw fun a => liftReal hw fun b => liftReal hw fun c =>
    single_block (mass x y) (fun d => endIndex (leaf G a b d) (edge G c.2 d.2))
      (D.s₃ (stem G a b) (leaf G a b c))
  simp only [expect_add] at s₁ s₂ s₃
  simp only [tally,firstSum,secondSum,avg3,avg4,avg,eval3,eval4,eval5,zero,one,second,
    third,fourth,fifth,Int.cast_add,expect_add]
  simp only [word,frame,stem,leaf] at l₁ l₂ l₃ l₄ s₀ s₁ s₂ s₃ ⊢
  linarith only [l₀,l₁,l₂,l₃,l₄,s₀,s₁,s₂,s₃]

theorem nonposTwo (o : Oriented G) {w : Weights (Draw V)} (hw : 0 ≤ w)
    (n : NegativePlan D) : secondSum G w (second D) ≤ 0 := by
  let f := fun a b => (second D (stem G a b) : ℝ)
  have eq := interchange w f
  have m : pair w (fun i => pair w fun j => f i j + f j i) ≤ 0 := by
    apply expect_nonpos hw
    intro i
    apply expect_nonpos hw
    intro j
    have e := n.two (stem G i j)
    simp only [stem,edge_flip o] at e
    unfold f stem
    exact_mod_cast e
  simp only [expect_add] at m
  change pair w (fun i => pair w (f i)) ≤ 0
  linarith only [m,eq]

theorem negative [Nonempty V] (h : Test G x y D.q) (n : NegativePlan D) :
    tally G (mass x y) D < 0 := by
  have hw := mass_nn h.nn h.nonneg
  have l : firstSum (mass x y) (one D) ≤ 0 := expect_nonpos hw fun i =>
    Int.cast_nonpos.mpr (n.one i.1)
  obtain ⟨i⟩ := ‹Nonempty V›
  have t := avg3_neg h.orient h.free hw ⟨(false,i),h.positive i⟩ n.three
  unfold tally
  have k : (zero D : ℝ) < 0 := by exact_mod_cast n.const
  linarith only [k,l,nonposTwo h.orient hw n,t,avg4_nonpos h.orient h.free hw n.four,
    avg_nonpos h.orient _ h.free hw n.five]

theorem validated (v : Sound D) (n : NegativePlan D) : Exclusion prior (target D.q) := by
  intro W _ _ H a p h bad
  have u := prepare h bad v.limit
  exact (negative u n).not_ge (nonnegative u v)


end Moments.Sharp
end

namespace Moments.Sharp
open Arc Fifth

theorem ok5 (v : Word) : (x5 v).ok = v.ok := by
  simp only [x5,Word.ok,Frame.ok,valid3,valid4,cyc_rot,
    Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem sym_x5 (f : Score) (v : Word) : S5 f (x5 v) = S5 f v := by
  have e : x5 (x5 (x5 (x5 (x5 v)))) = v := by
    obtain ⟨⟨⟨x,y,a⟩,⟨z,b,c⟩,⟨t,d,e⟩,m⟩,⟨⟨p,g,h⟩,u,w⟩⟩ := v
    simp only [x5,Fifth.flip_flip]
  simp only [S5,e]
  ac_rfl

def move (f : Word → Word) (u : Word) : Nat → Word
  | 0 => u
  | n+1 => f (move f u n)

theorem move_eq {α : Type} (s : Word → α) (f : Word → Word)
    (e : ∀ u, s (f u) = s u) (u : Word) (n : Nat) : s (move f u n) = s u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [move,e,ih]

def image (v : Word) (j : Nat) : Word :=
  move x2 (move x3 (move x4 (move x5 v (j % 5)) (j / 5 % 4))
    (j / 20 % 3)) (j / 60 % 2)

theorem image_ok (v : Word) (j : Nat) : (image v j).ok = v.ok := by
  rw [image,move_eq _ _ ok2,move_eq _ _ ok3,move_eq _ _ ok4,move_eq _ _ ok5]

theorem image_sum (f : Score) (v : Word) (j : Nat) : S5 f (image v j) = S5 f v := by
  rw [image,move_eq _ _ (sym_x2 f),move_eq _ _ (sym_x3 f),move_eq _ _ (sym_x4 f),
    move_eq _ _ (sym_x5 f)]

abbrev Guide := Frame → Nat × Nat

def tipID (l : Tip) : Nat := bitIndex l.l.r + 2 * arcIndex l.l.b + 6 * arcIndex l.l.d +
  18 * arcIndex l.n + 54 * arcIndex l.o

def height (g : Guide) (v : Word) : Nat := 162 * (g v.r).1 + tipID v.t
def active (g : Guide) (r : Frame) := decide (0 < (g r).1)
def hint (g : Guide) (v : Word) := ((g v.r).2 >>> (7 * tipID v.t)) % 128

def lower (g : Guide) (u v : Word) : Bool :=
  active g v.r && decide (height g v < height g u)

def checked (f : Score) (g : Guide) (u : Word) : Bool :=
  !u.ok || if hint g u < 120 then lower g u (image u (hint g u))
    else decide (S5 f u ≤ 0)

def scanAt (f : Score) (g : Guide) (r : Frame) : Bool :=
  (!r.ok || appears (active g) r) && (!active g r || overTip fun t => checked f g ⟨r,t⟩)

theorem pass {f : Score} {g : Guide}
    (a : ∀ s j, overFrame (scanAt f g) s j = true) : Negative f := by
  have all : ∀ r, scanAt f g r = true := overFrame_spec a
  have step (n : Nat) (u : Word) (he : height g u = n)
      (ha : active g u.r = true) (ho : u.ok = true) : S5 f u ≤ 0 := by
    induction n using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      have e := (Bool.and_eq_true_iff.mp (all u.r)).2
      simp only [ha,Bool.not_true,Bool.false_or] at e
      have y := overTip_spec e u.t
      change checked f g u = true at y
      simp only [checked,ho,Bool.not_true,Bool.false_or] at y
      split at y
      · simp only [lower,Bool.and_eq_true,decide_eq_true_eq] at y
        rw [← image_sum f u (hint g u)]
        exact ih _ (y.2.trans_eq he) _ rfl y.1 ((image_ok _ _).trans ho)
      exact of_decide_eq_true y
  have accept (r : Frame) (b : active g r = true) : accepts f r :=
    fun t => step _ ⟨r,t⟩ rfl b
  rintro ⟨r,t⟩ ht
  have ok : r.ok = true := by
    simp only [Word.ok,Bool.and_eq_true] at ht
    exact ht.1.1.1.1.1.1
  have hh : appears (active g) r = true := by
    simpa [ok] using (Bool.and_eq_true_iff.mp (all r)).1
  exact appears_spec accept (move2 (f := f)) move3 move4 r hh t ht

def small (D : Plan) : Bool :=
  decide (D.q ≤ 29000) && decide (zero D < 0) &&
  allB (fun p => approved (pack₁ p) (D.l₁ p) && decide (one D p ≤ 0)) &&
  allStem (fun s => approved (pack₂ s) (D.l₂ s) &&
    decide (second D s + second D ⟨s.q,s.p,s.a.flip⟩ ≤ 0))

def next (D : Plan) (s : Stem) : Bool := allLeaf fun j =>
  approved (pack₃ s j) (D.l₃ s j) && (!valid3 s j || decide (sym3 (third D) s j < 0))

def fourthCheck (D : Plan) (r : Frame) : Bool :=
  approved (pack₄ r) (D.l₄ r) &&
    (!r.ok || decide (sym4 (fourth D) r.s r.j r.k r.m ≤ 0))

def checkFull (D : Plan) (g : Guide) (r : Frame) : Bool :=
  fourthCheck D r && scanAt (fifth D) g r

theorem checks {D : Plan} {g : Guide} (p : small D = true) (q : ∀ s, next D s = true)
    (r : ∀ s j, overFrame (checkFull D g) s j = true) : Sound D ∧ NegativePlan D := by
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at p
  have a := allB_spec p.1.2
  have b := allStem_spec p.2
  have c (s j) := allLeaf_spec (q s) j
  have d (t) := overFrame_spec r t
  simp only [checkFull,fourthCheck,Bool.and_eq_true] at d
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a b c
  refine ⟨⟨p.1.1.1,fun i => (a i).1,fun i => (b i).1,fun i j => (c i j).1,
      fun t => (d t).1.1⟩, p.1.1.2, fun i => (a i).2, fun i => (b i).2, ?_, ?_, ?_⟩
  · intro s j z
    simpa [z] using (c s j).2
  · intro s j k m z
    simpa [Frame.ok,z] using (d ⟨s,j,k,m⟩).1.2
  apply pass (g := g)
  intro s j
  unfold overFrame
  have e (f : Arc → Bool) (z : ∀ i, f i = true) : allA f = true := by simp [allA,z]
  have l (f : Leaf → Bool) (z : ∀ i, f i = true) : allLeaf f = true := by
    simp [allLeaf,allB,allA,z]
  apply l
  intro k
  apply e
  intro m
  exact (d ⟨s,j,k,m⟩).2


end Moments.Sharp

namespace Moments.Sharp
open Arc Fifth

def inspect (D : Plan) (g : Guide) (r : Frame) : Bool :=
  overTip fun t => checked (fifth D) g ⟨r,t⟩

abbrev Slip (D : Plan) (g : Guide) := { r : Frame // inspect D g r = true }

def certify {D : Plan} {g : Guide} (r : Frame) (b : Option (Slip D g)) : Bool :=
  match b with
  | none => false
  | some z => decide (r.s = z.val.s ∧ r.j = z.val.j ∧ r.k = z.val.k ∧ r.m = z.val.m)

theorem certify_ok {D : Plan} {g : Guide} {r : Frame} {b : Option (Slip D g)}
    (h : certify r b = true) : inspect D g r = true := by
  cases b with
  | none => contradiction
  | some z =>
    have eq : r = z.val := by
      obtain ⟨s,j,k,m⟩ := r
      obtain ⟨⟨e,f,t,a⟩,u⟩ := z
      simp only [certify,decide_eq_true_eq] at h
      rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact eq.symm ▸ z.property

def compact (D : Plan) (g : Guide) (u : Frame → Option (Slip D g)) (r : Frame) : Bool :=
  fourthCheck D r && ((!r.ok || appears (active g) r) && (!active g r || certify r (u r)))

theorem complete {D : Plan} {g : Guide} {u : Frame → Option (Slip D g)}
    (p : small D = true) (q : ∀ s, next D s = true)
    (r : ∀ s j, overFrame (compact D g u) s j = true) : Sound D ∧ NegativePlan D := by
  apply checks (g := g) p q
  intro s j
  have e (f : Arc → Bool) (z : ∀ i, f i = true) : allA f = true := by simp [allA,z]
  have l (f : Leaf → Bool) (z : ∀ i, f i = true) : allLeaf f = true := by
    simp [allLeaf,allB,allA,z]
  unfold overFrame
  apply l
  intro k
  apply e
  intro m
  have y := overFrame_spec r ⟨s,j,k,m⟩
  simp only [compact,Bool.and_eq_true] at y
  simp only [checkFull,scanAt,Bool.and_eq_true]
  refine ⟨y.1,y.2.1,?_⟩
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp y.2.2).imp_right certify_ok)


end Moments.Sharp

end

#print axioms Moments.Sharp.validated
#print axioms Moments.Sharp.complete
