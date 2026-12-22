import LengthEight.DoubleLink
open List
namespace Overlap.Stars.Passage
abbrev Slot := W × W
abbrev Slots := List Slot
abbrev Score := W → W → Nat
variable {L : Bag} {P A B : Slots} {a b : Slot} {w : Score}

def Assignment (L : Bag) (P : Slots) :=
  (P.map Prod.fst).Perm L ∧ (P.map Prod.snd).Perm L

def score (w : Score) (P : Slots) := (P.map (fun a => w a.1 a.2)).sum

def Best (w : Score) (L : Bag) (P : Slots) :=
  Assignment L P ∧ ∀ B, Assignment L B → score w B ≤ score w P

theorem best_exists (w : Score) (L : Bag) (cap : ∀ x y, w x y ≤ 46) :
    ∃ P, Best w L P := by
  have bd : ∀ A : Slots, score w A ≤ 46*A.length := by
    intro A
    induction A with
    | nil => simp [score]
    | cons a A ih =>
      simp only [score,map_cons,sum_cons,length_cons] at *
      have := cap a.1 a.2
      omega
  have t : ∃ P, Assignment L P := ⟨L.zip L,by simp [Assignment,map_fst_zip (Nat.le_refl L.length),map_snd_zip (Nat.le_refl L.length)]⟩
  obtain ⟨n,_,h,e⟩ := peak (fun n => ∃ P, Assignment L P ∧ score w P = n) (46*L.length)
  have m (B : Slots) (q : Assignment L B) : score w B ≤ n := by
    have v := q.1.length_eq
    rw [length_map] at v
    apply e _ _ ⟨_,q,rfl⟩
    rw [←v]; exact bd _
  rcases h with h|⟨P,u,rfl⟩
  · obtain ⟨P,u⟩ := t
    exact ⟨_,u,fun B q => Nat.le_trans (m B q) (by omega)⟩
  exact ⟨_,u,m⟩

theorem top_up (nd : A.Nodup) (s : A ⊆ P) : ∃ B, P.Perm (A++B) := by
  induction A generalizing P with
  | nil => exact ⟨P,by simp⟩
  | cons a A ih =>
    obtain ⟨n,d⟩ := nodup_cons.mp nd
    obtain ⟨B,t⟩ := ih (P:=P.erase a) d (by
      intro x i
      exact (mem_erase_of_ne (by rintro rfl;contradiction)).mpr (s (mem_cons_of_mem _ i)))
    exact ⟨B,(perm_cons_erase (s (mem_cons_self ..))).trans (t.cons _)⟩

def gain (w : Score) (a : Slot) : Slots → Int
  | [] => 0
  | b::A => (w b.1 a.2 : Int) - w b.1 b.2 + gain w b A

theorem concat (w : Score) (a b : Slot) (A B : Slots) :
    gain w a (A++b::B) = gain w a (A++[b]) + gain w b B := by
  induction A generalizing a with
  | nil => simp [gain]
  | cons z A ih => simp only [cons_append,gain,ih z];omega

def lastCol (a : Slot) : Slots → W
  | [] => a.2
  | b::A => lastCol b A

theorem last_eq (a b : Slot) (A : Slots) : lastCol a (A++[b]) = b.2 := by
  induction A generalizing a with
  | nil => rfl
  | cons z A ih => exact ih z

theorem shift_cols (w : Score) (a : Slot) (A : Slots) :
    ∃ B : Slots, let t := lastCol a A
       B.map Prod.fst = A.map Prod.fst ∧
      (t::B.map Prod.snd).Perm (a.2::A.map Prod.snd) ∧
      (score w B : Int) = score w A + gain w a A := by
  induction A generalizing a with
  | nil => exact ⟨[],rfl,.refl _,by simp [score,gain]⟩
  | cons b A ih =>
    obtain ⟨B,p,q,h⟩ := ih b
    refine ⟨(b.1,a.2)::B,by simp [p],(Perm.swap ..).trans (q.cons _),?_⟩
    simp only [score,map_cons,sum_cons,gain] at *
    omega

theorem score_perm (v : P.Perm A) : score w P = score w A := by
    unfold score
    induction v with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap => simp;omega
    | trans _ _ i j => exact i.trans j

theorem optimal_cycle (p : Best w L P) (nd : (a::A).Nodup) (s : a::A ⊆ P) :
    gain w a A + w a.1 (lastCol a A) ≤ w a.1 a.2 := by
  obtain ⟨C,e⟩ := top_up nd s
  obtain ⟨B,f,g,h⟩ := shift_cols w a A
  have q : Assignment L (((a.1,lastCol a A)::B)++C) := by
    constructor
    · rw [map_append,map_cons,f]
      have k := (e.map Prod.fst).symm.trans p.1.1
      rw [map_append,map_cons] at k
      exact k
    rw [map_append,map_cons]
    have k := (e.map Prod.snd).symm.trans p.1.2
    rw [map_append,map_cons] at k
    exact (g.append_right _).trans k
  have u := p.2 _ q
  have eq : score w P = score w ((a::A)++C) := by
    exact score_perm e
  rw [eq] at u
  simp only [score,map_append,sum_append,map_cons,sum_cons] at u h
  omega
end Overlap.Stars.Passage
