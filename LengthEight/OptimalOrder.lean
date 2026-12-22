import LengthEight.Ordered
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I J K : Bag} {x y w opt g : W}

def Minimum (I : Bag) (w : W) := Covers I w ∧ ∀ v, Covers I v → w.length ≤ v.length

theorem move_uniform (u : Uniform I) (p : I.Perm J) : Uniform J :=
  fun _ m => u _ (p.mem_iff.mpr m)

theorem best_length (nd : I.Nodup) (u : Uniform I) (c : Covers I opt) (p : Best I J) :
    8*I.length ≤ opt.length + gain J := by
  by_cases e : I = []
  · subst I;simp
  obtain ⟨v,L,s,t,_,b⟩ := order nd u c e
  have := s.length_le
  have := p.2 _ t
  omega

theorem realize_best (nd : I.Nodup) (u : Uniform I) (p : Best I J) :
    ∃ w, Minimum I w ∧ w.length + gain J = 8*I.length := by
  obtain ⟨w,c,e⟩ := spell (move_uniform u p.1)
  rw [←p.1.length_eq] at e
  refine ⟨w,⟨fun _ m => c _ (p.1.mem_iff.mp m),?_⟩,e⟩
  intro v h
  have := best_length nd u h p
  omega

theorem optimum_order (nd : I.Nodup) (u : Uniform I) (m : Minimum I opt) (ne : I ≠ []) :
    ∃ J, Best I J ∧ Visits J opt ∧ opt.length + gain J = 8*I.length := by
  obtain ⟨v,L,⟨a,rfl⟩,p,t,b⟩ := order nd u m.1 ne
  have h (K : Bag) (q : I.Perm K) : (a++v).length + gain K ≤ 8*I.length := by
    obtain ⟨z,c,e⟩ := spell (move_uniform u q)
    have := m.2 z (fun _ j => c _ (q.mem_iff.mp j))
    rw [length_append] at this ⊢
    rw [←q.length_eq] at e
    omega
  have y := h _ p
  rw [length_append] at y
  have l : a=[] := length_eq_zero_iff.mp (by omega)
  subst a
  refine ⟨_,⟨p,?_⟩,t,by simp;omega⟩
  intro K q
  have := h K q
  simp only [nil_append] at this
  omega

theorem best_exists (_nd : I.Nodup) (u : Uniform I) : ∃ J, Best I J := by
  obtain ⟨n,_,h,t⟩ := peak (fun n => ∃ K, I.Perm K ∧ gain K = n) (8*I.length)
  have v : ∀ K, I.Perm K → gain K ≤ n := by
    intro K p
    obtain ⟨_,_,e⟩ := spell (move_uniform u p)
    rw [←p.length_eq] at e
    exact t _ (by omega) ⟨K,p,rfl⟩
  rcases h with h|⟨K,p,e⟩
  · exact ⟨I,.refl _,fun K q => Nat.le_trans (v K q) (by omega)⟩
  exact ⟨K,p,by rw [e];exact v⟩

def Violates (I J : Bag) (g : W) :=
  I.Nodup ∧ Uniform I ∧ Best I J ∧ Run I [g] ∧
    200*I.length < 12*g.length + 25*gain J

theorem linear_iff : Exact8 (fun _ => True) 25 12 ↔ ¬ ∃ I J g, Violates I J g := by
  rw [Eight.unrestricted_iff]
  constructor
  · rintro h ⟨I,J,g,n,u,p,r,e⟩
    obtain ⟨w,c,b⟩ := realize_best n u p
    exact h ⟨_,_,_,n,u,c.1,r,by omega⟩
  rintro h ⟨I,w,g,n,u,c,r,e⟩
  obtain ⟨J,p⟩ := best_exists n u
  have := best_length n u c p
  exact h ⟨_,_,_,n,u,p,r,by omega⟩
end Overlap.Ordered
