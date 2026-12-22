import LengthEight.Budget
open List
namespace Overlap.Stars.Exchange
open Cuts
variable {a m c d x r : Nat} {h y u b w : W} {D : List Nat} {H L B I : Bag} {opt g : W}

theorem same_tag {k : Option Nat} (t : Tagged a m c b k) (v : Tagged a m c w k) :
    CommonEdge b w := by
  apply shared_edge (p:=5) t.1 v.1 t.2.1 v.2.1 (by decide) t.2.2.1 v.2.2.1
  cases k with
  | none => rfl
  | some => simp only [tag];split <;> rfl

theorem unique_tag {k : Option Nat} (t : Tagged a m c b k)
    (nd : Clean 7 (b::B)) (j : w ∈ B) (v : Tagged a m c w k) : False := by
  obtain ⟨e,p,q⟩ := same_tag t v
  unfold Clean at nd
  rw [flatMap_cons,nodup_append] at nd
  exact nd.2.2 _ p _ (mem_flatMap.mpr ⟨w,j,q⟩) rfl

def choices (a m c r : Nat) (D : List Nat) (B : Bag) :=
  ∀ b ∈ B, ∃ k, Tagged a m c b k ∧ (k = none ∨ ∃ j ∈ r::D, k = some j)

theorem leftovers (p : choices a m c r [] B) (nd : Clean 7 B) : Budget B 19 := by
  have l : ∀ b ∈ B, b.length = 12 := by
    intro b e
    obtain ⟨_,t,_⟩ := p b e
    exact t.2.1
  have size : B.length ≤ 1 := by
    match B with
    | [] | [_] => simp
    | b::w::B =>
      obtain ⟨j,t,x⟩ := p b (by simp)
      obtain ⟨k,v,y⟩ := p w (by simp)
      have ne : j ≠ k := by rintro rfl;exact unique_tag t nd (w:=w) (by simp) v
      have h := t.2.2.2.1
      have i := v.2.2.2.1
      simp at x y
      grind
  apply raw
  intro T e
  have t : T.length = B.length := by rw [←e,length_map]
  have u : ∀ S : List Account, (∀ q ∈ S, q.word.length = 12) → letters S = 12*S.length := by
    intro S
    induction S with
    | nil => intro;rfl
    | cons q S ih =>
      intro z
      have i := ih (fun _ j => z _ (mem_cons_of_mem _ j))
      have j := z _ (mem_cons_self ..)
      simp only [letters,total,map_cons,sum_cons,length_cons] at i ⊢
      omega
  have := u T (fun _ k => l _ (e ▸ mem_map_of_mem k))
  unfold need
  omega

theorem matched (p : Pair4 h y) (s : site a m c d ∈ windows 6 y)
    (t : Tagged a m c b (some d)) : Budget [h,y,b] (-1) := by
  obtain ⟨u,k,j⟩ := t.2.2.2.2 d rfl
  have r : u ∈ windows 5 y :=
    win_iff.mpr ⟨(win_iff.mp k).1,(win_iff.mp k).2.trans (win_iff.mp s).2⟩
  have o := six_common (p:=4) (q:=5) (n:=5) p.2.2.2.1 t.1 p.2.1 t.2.1
    (by decide) (by decide) r j (by decide)
  apply ((solo h).append (linked_five o)).weaken
  have := p.1
  have := p.2.1
  have := t.2.1
  omega

theorem assign_fives (p : Spine a m c D L) (s : choices a m c r D B)
    (nd : Clean 7 B) : Budget (L++B) 19 := by
  induction p generalizing B with
  | nil => exact leftovers s nd
  | @add h y D L d t k _ ih =>
    have shrink {E : Bag} (e : E ⊆ B) (q : ∀ b ∈ E, ¬Tagged a m c b (some d)) :
        choices a m c r D E := by
      intro b i
      obtain ⟨o,w,g⟩ := s b (e i)
      refine ⟨o,w,?_⟩
      rcases g with z|⟨j,v,rfl⟩
      · exact .inl z
      have n : j ≠ d := by rintro rfl;exact q b i w
      exact .inr ⟨j,by simp at v ⊢;grind,rfl⟩
    by_cases f : ∃ b ∈ B, Tagged a m c b (some d)
    · obtain ⟨b,mB,tagged⟩ := f
      obtain ⟨A,C,rfl⟩ := mem_iff_append.mp mB
      have q : (A++b::C).Perm (b::(A++C)) := perm_middle
      have clean : Clean 7 (b::(A++C)) := (q.flatMap_right (windows 7)).nodup_iff.mp nd
      have tail : Clean 7 (A++C) := by
        unfold Clean at clean
        rw [flatMap_cons,nodup_append] at clean
        exact clean.2.1
      have r := ih (shrink (E:=A++C) (fun _ i => q.mem_iff.mpr (mem_cons_of_mem _ i))
        (fun _ j => unique_tag tagged clean j)) tail
      have move : (b::(L++(A++C))).Perm (L++(A++b::C)) :=
        perm_middle.symm.trans (q.symm.append_left L)
      exact (((matched t k tagged).append r).perm ((move.cons y).cons h)).weaken (by decide)
    · have r := ih (shrink (E:=B) (fun _ i => i) (fun b e u => f ⟨b,e,u⟩)) nd
      exact ((pair_budget t).append r).weaken (by decide)

def Fives (L : Bag) := ∃ P H B, Chain P H ∧
    (∀ b ∈ B, b.length = 12 ∧ ∃ h ∈ H, Meets h b) ∧ (P++B).Perm L

theorem shared_fives (p : Fives L) (nd : Clean 7 L) : Budget L 19 := by
  obtain ⟨P,H,B,t,z,o⟩ := p
  have e := (o.flatMap_right (windows 7)).nodup_iff.mpr nd
  rw [flatMap_append,nodup_append] at e
  obtain ⟨a,m,c,D,r,k,f⟩ := label_chain t e.1
  apply Budget.perm _ o
  apply assign_fives (r:=r) k _ e.2.1
  intro b j
  obtain ⟨l,h,i,t⟩ := z b j
  exact (f h i).2 b l t

theorem fives_bound (p : Fives L) (t : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*g.length + 156 ≤ 25*opt.length := by
  have := (shared_fives p (t.2.nodup_iff.mp nd)).cover t nd c pos run
  omega
end Overlap.Stars.Exchange
