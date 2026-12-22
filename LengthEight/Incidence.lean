import LengthEight.Competition
open List
namespace Overlap.Stars.Passage
open Exchange
variable {I L : Bag} {P : Slots} {x y opt g : W} {d : Int}
set_option maxHeartbeats 1000000

def BorderRisk (I : Bag) := ∃ y j, Terminal I y ∧ MatchAt y y j ∧
    ((j=6 ∧ y.length ≤ 11) ∨ (j=5 ∧ y.length ≤ 9))

def Independent (I : Bag) (P : Slots) :=
  (P.map Prod.fst).Nodup ∧ (P.map Prod.snd).Nodup ∧
    ∀ a ∈ P, Terminal I a.1 ∧ Terminal I a.2 ∧ MatchAt a.1 a.2 6 ∧
      a.1 ≠ a.2 ∧ a.1.length + a.2.length ≤ 19

def ChainRisk (I : Bag) :=
  ∃ x y z k, Terminal I x ∧ Terminal I y ∧ Terminal I z ∧
    MatchAt x y k ∧ MatchAt y z 6 ∧ y ≠ z ∧ x.length ≤ 14 ∧ 4 ≤ k ∧
    y.length+z.length ≤ 19 ∧ 0 < shortage y z 6 ∧
    toll x y k < initialPrice y + 25*k + shortage y z 6

theorem chain_risk (r : Ready I L) (nd : I.Nodup) (u : DoubleLink L) :
    BorderRisk I ∨ ChainRisk I := by
  obtain ⟨x,y,z,k,j,f,g,h,t⟩ := u
  obtain ⟨tx,ty,v,i⟩ := link_data r nd f
  obtain ⟨_,tz,w,l⟩ := link_data r nd g
  have a := tx.1.1
  have b := ty.1.1
  have c := tz.1.1
  by_cases e : y=z
  · subst z
    simp [shortage,toll,rebate,initialPrice,finalPrice] at h
    exact .inl ⟨_,_,ty,w,by omega⟩
  have s := shortage_bound b c l
  obtain ⟨rfl,m⟩ := s.2.2 e h
  have := s.2.1 e
  refine .inr ⟨x,y,z,k,tx,ty,tz,v,w,e,?_,?_,m,h,t⟩
  · unfold toll rebate finalPrice initialPrice at t
    by_cases eq : x=y
    · subst x;omega
    rw [ite_eq_right eq] at t
    repeat' first | omega | split at t
  unfold toll initialPrice finalPrice at t
  omega

theorem filtered {f : Slot → W} {p : Slot → Bool} (nd : (P.map f).Nodup) :
    ((P.filter p).map f).Nodup := by
  induction P with
  | nil => simp
  | cons a P ih =>
    rw [map_cons,nodup_cons] at nd
    rw [filter_cons]
    split
    · apply nodup_cons.mpr
      refine ⟨?_,ih nd.2⟩
      intro e
      obtain ⟨b,i,t⟩ := mem_map.mp e
      exact nd.1 (mem_map.mpr ⟨_,(mem_filter.mp i).1,t⟩)
    exact ih nd.2

theorem independent_needed (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Budget (L.filter looped) d) (no : ¬ BorderRisk I) :
    ∃ Q, Independent I Q ∧ 103 < d + 18*(Q.length : Int) := by
  obtain ⟨P,h,z⟩ := matching_needed b r t p
  let pos := fun a : Slot => decide (0 < demand L a.1 a.2)
  have test (a : Slot) (v : pos a = true) :
      (Terminal I a.1 ∧ Terminal I a.2 ∧ MatchAt a.1 a.2 6 ∧
       a.1 ≠ a.2 ∧ a.1.length + a.2.length ≤ 19) ∧ demand L a.1 a.2 ≤ 18 := by
    obtain ⟨k,m,_,e⟩ := demand_type r (x:=a.1) (y:=a.2) (of_decide_eq_true v)
    obtain ⟨i,j,s,_⟩ := link_data r b.1 m
    rcases e with ⟨e,o⟩|⟨e,rfl,o,l⟩
    · rw [←e] at s
      exact False.elim (no ⟨_,_,i,s,o⟩)
    exact ⟨⟨i,j,s,e,o⟩,l⟩
  refine ⟨P.filter pos,⟨filtered (h.1.nodup_iff.mpr (distinct r)),
    filtered (h.2.nodup_iff.mpr (distinct r)),fun a m => (test a (mem_filter.mp m).2).1⟩,?_⟩
  have bound : ∀ A : Slots, score (demand L) A ≤ 18*(A.filter pos).length := by
    intro A
    induction A with
    | nil => simp [score]
    | cons a A ih =>
      simp only [score,map_cons,sum_cons,filter_cons] at *
      split
      next i => rw [length_cons];have := (test _ i).2;omega
      next i => simp [pos] at i;omega
  have := bound P
  omega

theorem six_needed (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Budget (L.filter looped) 0) (no : ¬ BorderRisk I) :
    ∃ Q, Independent I Q ∧ 6 ≤ Q.length := by
  obtain ⟨Q,h,v⟩ := independent_needed b r t p no
  exact ⟨Q,h,by omega⟩

theorem input_risk (b : Beats I opt g) :
    Twin I ∨ BorderRisk I ∨ (ChainRisk I ∧ ∃ Q, Independent I Q ∧ 2 ≤ Q.length) := by
  by_cases u : Twin I
  · exact .inl u
  by_cases v : BorderRisk I
  · exact .inr (.inl v)
  obtain ⟨L,r,t⟩ := split_any b.1 b.2.1 b.2.2.2.1
  have p := single_budget r b.1 u
  have h := (chain_risk r b.1 (double_needed b r t p (by decide))).resolve_left v
  obtain ⟨Q,w,k⟩ := independent_needed b r t p v
  exact .inr (.inr ⟨h,Q,w,by omega⟩)
end Overlap.Stars.Passage
