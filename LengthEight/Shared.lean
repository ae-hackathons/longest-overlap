import LengthEight.FourSlots
open List
namespace Overlap.Stars
variable {pos : Account → Nat} {h g opt : W} {T U : List Account} {L I : Bag} {s t : Nat}

def Paid (T : List Account) (n : Nat) :=
  175*T.length ≤ 13*letters T + 6*total Account.cost T + n

theorem Paid.append {m n : Nat} (a : Paid T m) (b : Paid U n) : Paid (T++U) (m+n) := by
  simp only [Paid,letters,total,length_append,map_append,sum_append] at *
  omega

theorem Paid.perm {m : Nat} (a : Paid T m) (p : T.Perm U) : Paid U m := by
  unfold Paid letters at *
  rw [←p.length_eq,←total_perm _ p,←total_perm _ p]
  exact a

theorem cover_slots {n : Nat} (r : Region h pos s (s+4*n) T) : Paid T (52*n) := by
  induction n generalizing s T with
  | zero =>
    cases T with
    | nil => simp [Paid]
    | cons a T =>
      obtain ⟨_,_,_,_,i,j⟩ := r.1 a (mem_cons_self ..)
      omega
  | succ n ih =>
    let f := fun a => decide (pos a < s+4)
    have one : Region h pos s (s+4) (T.filter f) := by
      refine ⟨?_,(r.filter _).2⟩
      intro a m
      obtain ⟨v,u⟩ := mem_filter.mp m
      obtain ⟨x,y,z,q,b,_⟩ := r.1 _ v
      exact ⟨x,y,z,q,b,of_decide_eq_true u⟩
    have rest : Region h pos (s+4) (s+4+4*n) (T.filter (fun a => !f a)) := by
      refine ⟨?_,(r.filter _).2⟩
      intro a m
      obtain ⟨v,u⟩ := mem_filter.mp m
      obtain ⟨x,y,z,q,_,e⟩ := r.1 _ v
      simp [f] at u
      exact ⟨x,y,z,q,u,by omega⟩
    rw [show 52*(n+1) = 52+52*n by omega]
    have v : Paid (T.filter f) 52 := by have := four_slots one;unfold Paid;omega
    exact (Paid.append v (ih rest)).perm (filter_append_perm f _)

theorem apart_of_clean (c : Clean 7 (T.map Account.word)) : T.Pairwise Apart := by
  induction T with
  | nil => simp
  | cons a T ih =>
    unfold Clean at c
    rw [map_cons,flatMap_cons,nodup_append] at c
    refine pairwise_cons.mpr ⟨?_,ih c.2.1⟩
    intro b m e i j
    exact c.2.2 e i e (mem_flatMap.mpr ⟨b.word,mem_map_of_mem m,j⟩) rfl

/-- One host with any number of four-, five- and six-step attachments. -/
def Star (h : W) (L : Bag) :=
  7 < h.length ∧ ∀ w ∈ L, 11 ≤ w.length ∧ w.length ≤ 13 ∧ Meets w h

theorem leaves (p : Star h (T.map Account.word)) (c : Clean 7 (T.map Account.word))
    (u : T.Pairwise Safe) : Paid T (52*((h.length-4)/4)) := by
  apply cover_slots (s:=0) (h:=h) (pos:=site h)
  refine ⟨?_,u,apart_of_clean c⟩
  intro a m
  obtain ⟨i,j,k⟩ := p.2 a.word (mem_map_of_mem m)
  obtain ⟨z,y⟩ := position k p.1
  refine ⟨?_,?_,k.1,z,Nat.zero_le _,?_⟩
  · unfold width;omega
  · unfold width;omega
  unfold site;omega

theorem star_cost (p : Star h L) (nd : Clean 7 (h::L))
    (e : T.map Account.word = h::L) (u : T.Pairwise Safe) :
    Paid T 123 := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨e1,e2⟩ := cons.inj e
    subst h L
    unfold Clean at nd
    rw [flatMap_cons,nodup_append] at nd
    have f := leaves p nd.2.1 (pairwise_cons.mp u).2
    have := p.1
    simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at f ⊢
    omega

theorem star_bound (p : Star h L) (nd : Clean 7 (h::L))
    (c : Covers ((h::L).flatMap (windows 7)) opt) (run : Run (h::L) [g]) :
    12*g.length + 52 ≤ 25*opt.length := by
  obtain ⟨T,e,u,y⟩ := ledger run
  have b := star_cost p nd e u
  have z := letters_eq e
  have v := shortfall (I:=(h::L).flatMap (windows 7)) (L:=h::L)
    ⟨?_,Perm.refl _⟩ nd c
  · have j := e.symm
    have l : T.length = (h::L).length := by rw [j,length_map]
    have m := (c _ (mem_flatMap.mpr ⟨h,mem_cons_self ..,
      (win_ne p.1).choose_spec⟩)).length_le
    have := (win_iff.mp (win_ne p.1).choose_spec).1
    unfold Paid at b
    unfold letters at z b
    omega
  · intro x m
    rcases mem_cons.mp m with rfl|m
    · exact p.1
    have := (p.2 x m).1
    omega
end Overlap.Stars
