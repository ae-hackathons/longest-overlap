import LengthEight.SixValue
open List
namespace Overlap.Ordered
open Stars Stars.Exchange
variable {I L : Bag} {x y z v opt : W} {F : W → Nat}

def mass (F : W → Nat) (x : W) := 25*x.length + F (pre x) - (150 + F (post x))
def closedFee (F : W → Nat) (x : W) :=
  if first x = lastV x then 25 + F (pre x) - F (post x) else 0
def raised (L : Bag) (F : W → Nat) (z : W) :=
  if z ∈ L.map lastV then F (post z) else 25 + F (pre z)

theorem pre_first (x : W) : pre (first x) = pre x := by simp [first,pre,take_take]
theorem post_last (x : W) : post (lastV x) = post x := by
  unfold post lastV
  rw [length_drop,drop_drop,show x.length-7+(x.length-(x.length-7)-6)=x.length-6 by omega]

theorem step_mid (l : x.length=8) : post (first x) = pre (lastV x) := by
  unfold pre post first lastV
  rw [length_take,l,drop_take];rfl

theorem raised_lift (h : Lift6 F) (L : Bag) : Lift25 71 (raised L F) := by
  constructor
  · intro z
    have := h.1 (post z)
    have := h.1 (pre z)
    unfold raised;split <;> omega
  intro x l
  have u := h.2 (first x) (by simp [first,l])
  have v := h.2 (lastV x) (by simp [lastV,l])
  rw [step_mid l] at u
  unfold raised
  rw [step_mid l]
  have := h.1 (post (lastV x))
  split <;> split <;> omega

theorem mass_eq (h : Lift6 F) (l : 8 ≤ x.length) :
    mass F x + 150 + F (post x) = 25*x.length + F (pre x) := by
  have := h.1 (post x)
  unfold mass;omega

theorem raised_eq (r : Ready I L) (h : Lift6 F) (i : x ∈ L) :
    mass F x = mass25 (raised L F) x + closedFee F x := by
  have l := r.1.1 _ i
  have t := telescope25 (raised_lift h L) (x:=x) (by omega)
  have k := mass_eq (x:=x) h l
  unfold closedFee
  split
  next e =>
    rw [e] at t
    have a := h.2 (first x) (by simp [first];omega)
    rw [pre_first,e,post_last] at a
    omega
  next e =>
    have n : first x ∉ L.map lastV := by
      intro m
      obtain ⟨y,j,d⟩ := mem_map.mp m
      have := coincident r.2 j i (r.1.1 _ j) d
      subst y;exact e d.symm
    simp only [raised,ite_eq_left (mem_map_of_mem (f:=lastV) i),ite_eq_right n,pre_first,post_last] at t
    omega

theorem level_bound (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (h : Lift6 F) :
    pay (mass F) L + 104 ≤ 25*opt.length + pay (closedFee F) L := by
  have e : pay (mass F) L = pay (mass25 (raised L F)) L + pay (closedFee F) L := by
    rw [←Passage.pay_both]
    exact congrArg List.sum (map_congr_left fun _ i => raised_eq r h i)
  have := lower25 (raised_lift h L) r.1 nd c pos
  omega

def closedCost (x : W) :=
  if first x = lastV x then (if x.length=8 then 25 else if x.length=9 then 50 else 71) else 0

theorem closed_le (h : Lift6 F) (x : W) : closedFee F x ≤ closedCost x := by
  unfold closedFee closedCost
  split
  next e =>
    have u := h.1 (pre x)
    have p : pre x = pre (lastV x) := by rw [←e,pre_first]
    have q : post x = post (first x) := by rw [e,post_last]
    split
    next a =>
      rw [p,q,step_mid a]
      omega
    split
    next a =>
      let b := (x.drop 1).take 7
      have t := h.2 b (by simp [b,a])
      have v : post (first x) = pre b := by
        simp only [post,first,pre,b,length_take,a,drop_take,take_take];rfl
      have w : pre (lastV x) = post b := by
        simp only [post,lastV,pre,b,length_take,length_drop,a,drop_take,drop_drop];rfl
      rw [←v,←w] at t
      rw [p,q]
      omega
    omega
  exact Nat.le_refl _
end Overlap.Ordered
