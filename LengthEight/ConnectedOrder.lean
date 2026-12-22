import LengthEight.SplitOrder
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I J A B : Bag} {g opt : W}

/-- Connectivity uses positive overlaps in either direction, on the original inputs. -/
def Linked (I : Bag) := ¬ ∃ A B, I.Perm (A++B) ∧ A ≠ [] ∧ B ≠ [] ∧ Cross A B

theorem smaller (b : Beats I opt g) (q : ¬ Linked I) :
    ∃ K v w, K.length < I.length ∧ K ⊆ I ∧ Beats K v w := by
  obtain ⟨A,B,p,a,h,c⟩ := Classical.byContradiction (fun e => q e)
  obtain ⟨nd,u,co,t,k⟩ := b
  obtain ⟨J,r⟩ := best_exists nd u
  obtain ⟨o,m,_⟩ := realize_best nd u r
  obtain ⟨x,y,f,l,e⟩ := opt_split nd u p c m
  obtain ⟨v,w,j,i,d⟩ := greedy_split t p a h c
  have := m.2 opt co
  have z := p.length_eq
  rw [length_append] at z
  have := length_pos_iff.mpr a
  have := length_pos_iff.mpr h
  have s := nodup_append.mp (p.nodup_iff.mp nd)
  have sa : A ⊆ I := fun _ m => p.mem_iff.mpr (mem_append_left _ m)
  have sb : B ⊆ I := fun _ m => p.mem_iff.mpr (mem_append_right _ m)
  by_cases yb : 25*x.length < 12*v.length
  · exact ⟨A,x,v,by omega,sa,s.1,fun _ m => u _ (sa m),f.1,j,yb⟩
  exact ⟨B,y,w,by omega,sb,s.2.1,fun _ m => u _ (sb m),l.1,i,by omega⟩

theorem connected_witness (b : Beats I opt g) :
    ∃ K v w, K ⊆ I ∧ Linked K ∧ Beats K v w := by
  generalize q : I.length = n
  induction n using Nat.strongRecOn generalizing I opt g with
  | ind n ih =>
    by_cases t : Linked I
    · exact ⟨I,opt,g,fun _ i => i,t,b⟩
    obtain ⟨X,v,w,a,s,r⟩ := smaller b t
    obtain ⟨K,y,z,m,h,l⟩ := ih _ (by rw [q] at a;exact a) r rfl
    exact ⟨K,y,z,fun _ i => s (m i),h,l⟩

def Piecewise (I : Bag) := ∀ K : Bag, K ⊆ I → K.Nodup → Linked K → Extended K

theorem piecewise_bound (nd : I.Nodup) (u : Uniform I) (c : Covers I opt) (t : Run I [g])
    (q : Piecewise I) : 12*g.length ≤ 25*opt.length := by
  apply Nat.le_of_not_gt
  intro k
  obtain ⟨K,v,w,s,l,r⟩ := connected_witness (I:=I) (opt:=opt) (g:=g) ⟨nd,u,c,t,k⟩
  exact (obstruction r).1 (q K s r.1 l)

theorem union_exact : Exact8 (fun I => Extended I ∨ Piecewise I) 25 12 := by
  constructor
  · rintro I opt g nd u (h|h) c t
    · exact ordered_exact.1 I opt g nd u h c t
    exact piecewise_bound nd u c t h
  intro p q a b
  obtain ⟨I,o,g,n,u,h,e,c,r,k,t⟩ := ordered_exact.2 p q a b
  exact ⟨I,o,g,n,u,.inl h,e,c,r,k,t⟩

def Remaining (I : Bag) (g : W) :=
  I.Nodup ∧ Uniform I ∧ Run I [g] ∧ Linked I ∧ ¬ Extended I ∧
  ∃ L M, Ready I L ∧ Stopped L M ∧ Run M [g] ∧ ¬ ClearedNow L ∧
    pay risk7 L + pay risk6 M ≤ pay penalty I ∧
    ∀ J, Best I J → (104 + sumPath gap J < pay risk7 L + pay risk6 M ∧
      200*I.length < 12*g.length + 25*gain J)

theorem remaining_iff : Exact8 (fun _ => True) 25 12 ↔ ¬ ∃ I g, Remaining I g := by
  rw [Eight.unrestricted_iff]
  constructor
  · rintro h ⟨I,g,n,u,t,_,_,L,M,_,_,_,_,_,a⟩
    obtain ⟨J,p⟩ := best_exists n u
    obtain ⟨o,m,e⟩ := realize_best n u p
    have := (a _ p).2
    exact h ⟨I,o,g,n,u,m.1,t,by omega⟩
  rintro h ⟨I,opt,g,b⟩
  obtain ⟨K,v,w,_,l,r⟩ := connected_witness b
  obtain ⟨y,L,M,d,s,t,a,f,k⟩ := obstruction r
  obtain ⟨n,u,c,j,e⟩ := r
  apply h
  refine ⟨K,w,n,u,j,l,y,L,M,d,s,t,a,f,?_⟩
  intro J p
  have := best_length n u c p
  exact ⟨k J p,by omega⟩
end Overlap.Ordered
