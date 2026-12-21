import LengthEight.Spacing
open List
namespace Overlap.Stars
variable {pos : Account → Nat} {h w : W} {T : List Account} {a b : Account} {s t : Nat}

noncomputable def place (h w : W) : Nat := by
  classical
  exact if u : ∃ i, Spot h w i ∧ i+7 < h.length then Classical.choose u else 0

theorem position (m : Meets w h) (len : 7 < h.length) :
    Spot h w (place h w) ∧ place h w + 7 < h.length := by
  obtain ⟨i,f⟩ := locate m
  have e : ∃ i, Spot h w i ∧ i+7 < h.length := by
    by_cases a : i+7 < h.length
    · exact ⟨i,f,a⟩
    obtain ⟨l,j,v,k⟩ := f
    refine ⟨0,⟨by omega,j,v,?_⟩,by omega⟩
    intro t ht
    rw [k _ ht,step m.2.1 (by omega : h.length=i+7) ht,Nat.zero_add]
  unfold place
  rw [dite_eq_left e]
  exact Classical.choose_spec e

noncomputable def site (h : W) (a : Account) := place h a.word
def width (a : Account) := a.word.length - 7
def Apart (a b : Account) := ∀ e ∈ windows 7 a.word, e ∉ windows 7 b.word
def Region (h : W) (pos : Account → Nat) (s t : Nat) (T : List Account) :=
  (∀ a ∈ T, 4 ≤ width a ∧ width a ≤ 6 ∧ ClosedAt 7 a.word ∧
    Spot h a.word (pos a) ∧ s ≤ pos a ∧ pos a < t) ∧
    T.Pairwise Safe ∧ T.Pairwise Apart

theorem Region.filter (r : Region h pos s t T) (f : Account → Bool) :
    Region h pos s t (T.filter f) := by
  exact ⟨fun _ m => r.1 _ (mem_filter.mp m).1,r.2.1.filter _,r.2.2.filter _⟩

def Gap (pos : Account → Nat) (k : Nat) (a b : Account) :=
  pos a + k ≤ pos b ∨ pos b + k ≤ pos a

theorem together {P Q : Account → Account → Prop} (p : T.Pairwise P) (q : T.Pairwise Q) :
    T.Pairwise (fun a b => P a b ∧ Q a b) := by
  apply pairwise_iff_forall_sublist.mpr
  exact fun f => ⟨pairwise_iff_forall_sublist.mp p f,pairwise_iff_forall_sublist.mp q f⟩

theorem pair_geometry (r : Region h pos s t T) :
    T.Pairwise (fun a b =>
      (width a = width b → Gap pos (8-width a) a b) ∧
      (¬ Gap pos 2 a b → 14 ≤ width a+width b+a.cost+b.cost)) := by
  have pairs : T.Pairwise (fun a b => Safe a b ∧ Apart a b) := by
    exact together r.2.1 r.2.2
  apply Pairwise.imp_of_mem _ pairs
  intro a b ma mb z
  obtain ⟨la,_,ca,sa,_⟩ := r.1 _ ma
  obtain ⟨lb,_,cb,sb,_⟩ := r.1 _ mb
  have ea : a.word.length = width a + 7 := by unfold width at *;omega
  have eb : b.word.length = width b + 7 := by unfold width at *;omega
  unfold Gap
  by_cases m : pos a ≤ pos b
  · rw [show pos b = pos a + (pos b-pos a) by omega] at sb
    constructor
    · intro e
      rw [←e] at eb
      have := spaced ca cb ea eb (by omega) sa sb z.2
      omega
    intro n
    exact near ca cb ea eb (by omega) (by omega) sa sb (by omega) z.1
  rw [show pos a = pos b + (pos a-pos b) by omega] at sa
  constructor
  · intro e
    rw [e] at ea
    have := spaced cb ca eb ea (by omega) sb sa (fun x i j => z.2 x j i)
    omega
  intro n
  have := near cb ca eb ea (by omega) (by omega) sb sa (by omega) z.1.symm
  omega

theorem at_most_two (r : Region h pos s (s+4) T) (g : T.Pairwise (Gap pos 2)) :
    T.length ≤ 2 := by
  match T with
  | [] | [_] | [_,_] => simp
  | a::b::c::L =>
    obtain ⟨x,y⟩ := pairwise_cons.mp g
    have ab := x b (by simp)
    have ac := x c (by simp)
    have bc := (pairwise_cons.mp y).1 c (by simp)
    obtain ⟨_,_,_,_,u,v⟩ := r.1 a (by simp)
    obtain ⟨_,_,_,_,i,j⟩ := r.1 b (by simp)
    obtain ⟨_,_,_,_,k,l⟩ := r.1 c (by simp)
    unfold Gap at *
    omega

theorem pair_budget (T : List Account) :
    T.Pairwise (fun a b => a.cost+b.cost ≤ total Account.cost T) := by
  induction T with
  | nil => simp
  | cons a T ih =>
    apply pairwise_cons.mpr
    have z : total Account.cost (a::T) = a.cost + total Account.cost T := rfl
    constructor
    · intro b m
      obtain ⟨x,y,rfl⟩ := mem_iff_append.mp m
      simp [total];omega
    apply Pairwise.imp _ ih
    intro x y v
    omega
end Overlap.Stars
