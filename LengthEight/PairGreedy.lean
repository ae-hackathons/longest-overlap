import LengthEight.BlockOrder
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {A : List Nat} {I J : Bag} {g : W} {T : List Account}

theorem run_infix (t : Run I J) : ∀ x ∈ I, ∃ y ∈ J, x <:+: y := by
  induction t with
  | reorder p => exact fun x i => ⟨x,p.mem_iff.mp i,infix_refl _⟩
  | trans _ _ a b =>
    intro x i
    obtain ⟨y,j,r⟩ := a _ i
    obtain ⟨z,k,s⟩ := b _ j
    exact ⟨z,k,r.trans s⟩
  | join x v y L _ =>
    intro w m
    simp only [mem_cons] at m
    rcases m with rfl|rfl|i
    · exact ⟨_,mem_cons_self ..,(prefix_append ..).isInfix⟩
    · exact ⟨_,mem_cons_self ..,by rw [append_assoc];exact (suffix_append ..).isInfix⟩
    exact ⟨_,mem_cons_of_mem _ i,infix_refl _⟩

theorem run_covers (t : Run I [g]) : Covers I g := by
  intro x m
  obtain ⟨y,j,h⟩ := run_infix t _ m
  rw [mem_singleton.mp j] at h
  exact h

theorem forced_savings (s : T.Pairwise Safe) (e : T.map Account.word = Stress.inputs A) :
    12*A.length ≤ total Account.cost T ∧ total (fun a => a.word.length) T = 16*A.length := by
  induction A generalizing T with
  | nil =>
    simp [Stress.inputs] at e
    subst T; simp [total]
  | cons i A ih =>
    change T.map Account.word = Stress.x i::Stress.y i::Stress.inputs A at e
    match T with
    | [] => contradiction
    | [_] => simp at e
    | a::b::T =>
      simp only [map_cons,cons.injEq] at e
      have t := (pairwise_cons.mp s).1 b (mem_cons_self ..)
      have k := caps a b
      obtain ⟨u,v⟩ := t
      rw [e.1,e.2.1] at u v
      have q : 6 ≤ cap a b := u ((Stress.x i).drop 2) (drop_suffix ..) ⟨[4*i,4*i+1],rfl⟩
      have p : 6 ≤ cap b a := v ((Stress.y i).drop 2) (drop_suffix ..) ⟨[4*i+2,4*i+3],rfl⟩
      specialize ih (pairwise_cons.mp (pairwise_cons.mp s).2).2 e.2.2
      have l : a.word.length=8 := by rw [e.1];rfl
      have m : b.word.length=8 := by rw [e.2.1];rfl
      simp only [total,map_cons,sum_cons,length_cons] at ih ⊢
      omega

theorem greedy_optimal (nd : A.Nodup) (t : Run (Stress.inputs A) [g]) :
    Minimum (Stress.inputs A) g ∧ g.length = 10*A.length := by
  obtain ⟨T,e,s,c⟩ := ledger t
  obtain ⟨_,_,w,h,l⟩ := pair_exact nd
  have a := run_covers t
  have b := h.2 g a
  have := forced_savings s e
  exact ⟨⟨a,fun v i => by have := h.2 v i;omega⟩,by omega⟩
end Overlap.Ordered
