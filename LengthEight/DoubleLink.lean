import LengthEight.Schedule
open List
namespace Overlap.Stars.Passage
open Exchange
variable {I L : Bag} {x y z opt g : W} {d : Int} {k j : Nat}
set_option maxHeartbeats 1200000

def shortage (x y : W) (k : Nat) := initialPrice y + 25*k - toll x y k

def request (L : Bag) (x : W) (n : Nat) :=
  first x ≠ lastV x ∧ ∃ y ∈ L, first y ≠ lastV y ∧
    ∃ v : W, v <:+ x ∧ v <+: y ∧ v.length ≤ 6 ∧ n = shortage x y v.length

noncomputable def reserve (L : Bag) (x : W) := Classical.choose (peak (request L x) 46)

theorem shortage_bound (a : 7 < x.length) (b : 7 < y.length) (l : k ≤ 6) :
    shortage x y k ≤ 46 ∧ (x ≠ y → shortage x y k ≤ 18) ∧
      (x ≠ y → 0 < shortage x y k → k = 6 ∧ x.length + y.length ≤ 19) := by
  unfold shortage toll rebate initialPrice finalPrice
  by_cases e : x=y
  · subst y;simp;omega
  rw [ite_eq_right e]
  repeat' first | omega | split

def DoubleLink (L : Bag) :=
  ∃ x y z k j, Link L x y k ∧ Link L y z j ∧ 0 < shortage y z j ∧
    toll x y k < initialPrice y + 25*k + shortage y z j

theorem attained (m : x ∈ L) (l : 0 < reserve L x) :
    ∃ y k, Link L x y k ∧ reserve L x = shortage x y k := by
  have t : reserve L x = 0 ∨ request L x (reserve L x) :=
    (Classical.choose_spec (peak (request L x) 46)).2.1
  rcases t with a|⟨i,y,n,j,v,s,p,b,h⟩
  · omega
  exact ⟨y,v.length,⟨m,i,n,j,v,s,p,rfl,b⟩,h⟩

theorem link_limit (r : Ready I L) (h : Link L x y k) : shortage x y k ≤ reserve L x := by
  obtain ⟨m,i,n,j,v,s,p,rfl,b⟩ := h
  exact (Classical.choose_spec (peak (request L x) 46)).2.2 _
    (shortage_bound (r.1.1 x m) (r.1.1 y n) b).1 ⟨i,y,n,j,v,s,p,b,rfl⟩

theorem single_link (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (no : ¬ DoubleLink L) : 12*(g.length : Int) + 85 ≤ 25*(opt.length : Int) + d := by
  let F : W → Nat := fun w => min 18 (reserve L w)
  have lt : ∀ x ∈ L, F x = reserve L x := by
    intro x m
    apply Nat.min_eq_right
    by_cases l : 0 < reserve L x
    · obtain ⟨y,k,h,e⟩ := attained m l
      by_cases u : x=y
      · subst y
        exact False.elim (no ⟨x,x,x,k,k,h,h,by omega,by unfold shortage at e;omega⟩)
      have z := h
      obtain ⟨_,_,n,_,v,_,_,_,b⟩ := z
      rw [e]
      exact (shortage_bound (r.1.1 x m) (r.1.1 y n) b).2.1 u
    omega
  have h : Schedule L (fun _ => 0) F := by
    intro x y k t
    rw [lt _ t.1,lt _ t.2.2.1]
    by_cases l : 0 < reserve L y
    · obtain ⟨z,j,u,e⟩ := attained t.2.2.1 l
      have b := Nat.le_of_not_gt (fun a => no ⟨x,y,z,k,j,t,u,by omega,a⟩)
      omega
    have := link_limit r t
    unfold shortage at this
    omega
  have := schedule_bound r nd c pos run p h (fun w => Nat.min_le_left 18 (reserve L w)) (by decide)
  rw [flat_charge,Nat.mul_zero] at this
  omega

theorem double_needed (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Budget (L.filter looped) d) (l : d ≤ 85) : DoubleLink L := by
  obtain ⟨nd,u,c,s,q⟩ := b
  by_cases e : DoubleLink L
  · exact e
  have := single_link r nd c (long_opt s u c) t p e
  omega

end Overlap.Stars.Passage
