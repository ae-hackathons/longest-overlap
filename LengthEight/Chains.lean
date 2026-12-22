import LengthEight.Walks
open List
namespace Overlap.Stars.Exchange
variable {I L : Bag} {x y z opt g : W} {d : Int} {k j : Nat}

def Cascade (L : Bag) :=
  ∃ x y z k j, Link L x y k ∧ Link L y z j ∧ 0 < gap y z j ∧
    debit x y k < initialPrice y + 25*k + gap y z j

theorem achieved_mem (m : x ∈ L) (l : 0 < extra L x) :
    ∃ y k, Link L x y k ∧ extra L x = gap x y k := by
  have t : extra L x = 0 ∨ witness L x (extra L x) :=
    (Classical.choose_spec (peak (witness L x) 46)).2.1
  rcases t with a|⟨i,y,n,j,v,s,p,b,h⟩
  · omega
  exact ⟨y,v.length,⟨m,i,n,j,v,s,p,rfl,b⟩,h⟩

theorem pay_link (r : Ready I L) (h : Link L x y k) : gap x y k ≤ extra L x := by
  obtain ⟨m,i,n,j,v,s,p,rfl,b⟩ := h
  exact (Classical.choose_spec (peak (witness L x) 46)).2.2 _
    (gap_bound (r.1.1 x m) (r.1.1 y n) b).1 ⟨i,y,n,j,v,s,p,b,rfl⟩

theorem isolated (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (no : ¬ Cascade L) : 12*(g.length : Int) + 81 ≤ 25*(opt.length : Int) + d := by
  let F : W → Nat := fun w => min 22 (extra L w)
  have lt : ∀ x ∈ L, F x = extra L x := by
    intro x m
    apply Nat.min_eq_right
    by_cases l : 0 < extra L x
    · obtain ⟨y,k,h,e⟩ := achieved_mem m l
      by_cases u : x=y
      · subst y
        exact False.elim (no ⟨x,x,x,k,k,h,h,by omega,by unfold gap at e;unfold debit;omega⟩)
      have z := h
      obtain ⟨_,_,n,_,v,_,_,_,b⟩ := z
      rw [e]
      exact (gap_bound (r.1.1 x m) (r.1.1 y n) b).2.1 u
    omega
  have h : Routing L (fun _ => 0) F := by
    intro x y k t
    rw [lt _ t.1,lt _ t.2.2.1]
    by_cases l : 0 < extra L y
    · obtain ⟨z,j,u,e⟩ := achieved_mem t.2.2.1 l
      have b := Nat.le_of_not_gt (fun a => no ⟨x,y,z,k,j,t,u,by omega,a⟩)
      omega
    have := pay_link r t
    unfold gap at this
    unfold debit
    omega
  have := route_bound r nd c pos run p h (fun w => Nat.min_le_left 22 (extra L w)) (by decide)
  rw [flat_charge,Nat.mul_zero] at this
  omega

theorem cascade_needed (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Budget (L.filter looped) d) (l : d ≤ 81) : Cascade L := by
  obtain ⟨nd,u,c,s,q⟩ := b
  by_cases e : Cascade L
  · exact e
  have := isolated r nd c (long_opt s u c) t p e
  omega

theorem open_barrier (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : ∀ x ∈ L, first x ≠ lastV x) :
    Cascade L ∧ (∃ x n, Walk L (fun _ => 0) x n ∧ 103 < n) ∧
      3 ≤ (L.filter (fun x => decide (0 < extra L x))).length := by
  have z := no_closed p
  refine ⟨cascade_needed b r t z (by decide),obstruction b r t z (by decide)
    (by simp [flat_charge]),?_⟩
  have e : L.filter looped = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro x m
    have i := mem_filter.mp m
    exact p _ i.1 (of_decide_eq_true i.2)
  have j := sparse b r t (n:=46) (by rw [e];exact .nil) (by
    rintro x m k ⟨_,y,n,_,v,_,_,l,rfl⟩
    exact (gap_bound (r.1.1 x m) (r.1.1 y n) l).1)
  omega
end Overlap.Stars.Exchange
