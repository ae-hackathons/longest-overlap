import LengthEight.Rotation
open List
namespace Overlap.Stars.Passage
variable {L : Bag} {P A B : Slots} {a b : Slot} {w : Score}

def Route (w : Score) (P : Slots) (a : Slot) (n : Nat) :=
  ∃ A, (a::A).Nodup ∧ a::A ⊆ P ∧ gain w a A = (n : Int)

noncomputable def pot (w : Score) (P : Slots) (a : Slot) :=
  Classical.choose (peak (Route w P a) (w a.1 a.2))

theorem optimum (p : Best w L P) (i : a ∈ P) :
    pot w P a ≤ w a.1 a.2 ∧ Route w P a (pot w P a) ∧
    ∀ A, (a::A).Nodup → a::A ⊆ P → gain w a A ≤ pot w P a := by
  obtain ⟨x,y,z⟩ := Classical.choose_spec (peak (Route w P a) (w a.1 a.2))
  unfold pot
  refine ⟨x,?_,?_⟩
  · rcases y with y|y
    · rw [y]
      exact ⟨[],by simp,by simpa,rfl⟩
    exact y
  intro A d s
  have := optimal_cycle p d s
  by_cases h : 0 ≤ gain w a A
  · have := z (gain w a A).toNat (by omega) ⟨A,d,s,by omega⟩
    omega
  omega

theorem extend_route (p : Best w L P) (i : a ∈ P) (j : b ∈ P) :
    w a.1 b.2 + pot w P a ≤ w a.1 a.2 + pot w P b := by
  by_cases eq : a=b
  · subst b;omega
  obtain ⟨A,d,s,h⟩ := (optimum p i).2.1
  have up := (optimum p j).2.2
  by_cases m : b ∈ A
  · obtain ⟨U,V,rfl⟩ := mem_iff_append.mp m
    have q := nodup_append.mp (show ((a::U)++b::V).Nodup from d)
    have l : (a::(U++[b])).Nodup := by
      change ((a::U)++[b]).Nodup
      refine nodup_append.mpr ⟨q.1,by simp,?_⟩
      intro x ix y iy
      obtain rfl := mem_singleton.mp iy
      exact q.2.2 _ ix _ (mem_cons_self ..)
    have z : a::(U++[b]) ⊆ P := by
      intro x ix
      apply s
      simp only [mem_cons,mem_append] at *
      grind
    have t := optimal_cycle p l z
    rw [last_eq] at t
    rw [concat] at h
    have r := up V q.2.1 (fun _ k => s (mem_append_right (a::U) k))
    omega
  have r := up (a::A) (nodup_cons.mpr ⟨by simp [Ne.symm eq,m],d⟩)
    (by intro x k;rcases mem_cons.mp k with rfl|u;exact j;exact s u)
  rw [gain] at r
  omega

theorem extract (h : Slot → Nat) (k : Slot → W) (n : (P.map k).Nodup) :
    ∃ f : W → Nat, ∀ a ∈ P, f (k a) = h a := by
  induction P with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons a P ih =>
    rw [map_cons,nodup_cons] at n
    obtain ⟨f,e⟩ := ih n.2
    refine ⟨fun x => if x=k a then h a else f x,?_⟩
    intro b m
    rcases mem_cons.mp m with rfl|j
    · simp
    have t : k b ≠ k a := fun eq => n.1 (eq ▸ mem_map_of_mem j)
    simp [t,e _ j]

theorem duality (nd : L.Nodup) (p : Best w L P) :
    ∃ F H : W → Nat, pay F L + pay H L = score w P ∧
      ∀ x ∈ L, ∀ y ∈ L, w x y ≤ H x + F y := by
  obtain ⟨F,m⟩ := extract (pot w P) Prod.snd (p.1.2.nodup_iff.mpr nd)
  obtain ⟨H,n⟩ := extract (fun a => w a.1 a.2 - pot w P a) Prod.fst (p.1.1.nodup_iff.mpr nd)
  refine ⟨F,H,?_,?_⟩
  · have aux : ∀ A : Slots, A ⊆ P → pay F (A.map Prod.snd) + pay H (A.map Prod.fst) = score w A := by
      intro A
      induction A with
      | nil => simp [pay,score]
      | cons a A ih =>
        intro s
        have i := s (mem_cons_self ..)
        have := (optimum p i).1
        specialize ih (fun _ j => s (mem_cons_of_mem _ j))
        simp only [pay,score,map_cons,sum_cons,m _ i,n _ i] at ih ⊢
        omega
    rw [←pay_perm p.1.2,←pay_perm (f:=H) p.1.1]
    exact aux P (fun _ i => i)
  intro x i y j
  obtain ⟨a,u,rfl⟩ := mem_map.mp (p.1.1.mem_iff.mpr i)
  obtain ⟨b,v,rfl⟩ := mem_map.mp (p.1.2.mem_iff.mpr j)
  rw [m _ v,n _ u]
  have := extend_route p u v
  omega
end Overlap.Stars.Passage
