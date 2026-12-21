import LengthEight.Packing
open List
namespace Overlap.Stars
variable {pos : Account → Nat} {h : W} {T : List Account} {s : Nat}

def atWidth (k : Nat) (a : Account) := decide (width a = k)
def atMost (k : Nat) (a : Account) := decide (width a ≤ k)
def cnt (k : Nat) (T : List Account) := (T.filter (atWidth k)).length

theorem numbers (r : Region h pos s (s+4) T) :
    cnt 4 T ≤ 1 ∧ cnt 5 T ≤ 2 ∧ cnt 6 T ≤ 2 := by
  have same (k : Nat) : (T.filter (atWidth k)).Pairwise (Gap pos (8-k)) := by
    apply Pairwise.imp_of_mem _ (pair_geometry (r.filter (atWidth k)))
    intro a b ma mb u
    have a1 : width a = k := of_decide_eq_true (mem_filter.mp ma).2
    have b1 : width b = k := of_decide_eq_true (mem_filter.mp mb).2
    rw [←a1]
    exact u.1 (by omega)
  refine ⟨?_,at_most_two (r.filter _) (Pairwise.imp ?_ (same 5)),at_most_two (r.filter _) (same 6)⟩
  · have u := same 4
    have q := r.filter (atWidth 4)
    unfold cnt
    generalize T.filter (atWidth 4) = V at u q ⊢
    match V with
    | [] | [_] => simp
    | a::b::R =>
      have t := (pairwise_cons.mp u).1 b (mem_cons_self ..)
      obtain ⟨_,_,_,_,x,y⟩ := q.1 a (by simp)
      obtain ⟨_,_,_,_,i,j⟩ := q.1 b (by simp)
      unfold Gap at t
      omega
  · intro a b u
    unfold Gap at *
    omega

theorem light_separation (r : Region h pos s (s+4) T) {k : Nat}
    (l : 2*k + total Account.cost T < 15) :
    (T.filter (atMost k)).length ≤ 2 := by
  apply at_most_two (r.filter _)
  apply Pairwise.imp_of_mem _ ((together (pair_geometry r) (pair_budget T)).filter (atMost k))
  intro a b ma mb z
  have a1 : width a ≤ k := of_decide_eq_true (mem_filter.mp ma).2
  have b1 : width b ≤ k := of_decide_eq_true (mem_filter.mp mb).2
  obtain ⟨⟨a2,_,_⟩,b2,_,_⟩ := And.intro (r.1 _ (mem_filter.mp ma).1) (r.1 _ (mem_filter.mp mb).1)
  obtain ⟨⟨eq,cl⟩,lim⟩ := z
  apply Classical.byContradiction
  intro no
  have := cl no
  by_cases e : width a = width b
  · have := eq e
    have := (r.1 _ (mem_filter.mp ma).1).2.1
    unfold Gap at *
    omega
  omega

theorem counts (r : ∀ a ∈ T, 4 ≤ width a ∧ width a ≤ 6) :
    (T.filter (atMost 5)).length = cnt 4 T + cnt 5 T ∧
    (T.filter (atMost 6)).length = T.length ∧
    T.length = cnt 4 T + cnt 5 T + cnt 6 T ∧
    letters T = 11*cnt 4 T + 12*cnt 5 T + 13*cnt 6 T := by
  induction T with
  | nil => simp [cnt,letters,total]
  | cons a T ih =>
    have v := ih (fun _ m => r _ (mem_cons_of_mem _ m))
    obtain ⟨x,y⟩ := r _ (mem_cons_self ..)
    have e : a.word.length = width a + 7 := by unfold width at *;omega
    have g : width a = 4 ∨ width a = 5 ∨ width a = 6 := by omega
    simp only [cnt,letters,total] at v ⊢
    rcases g with d|d|d <;>
      simp [atMost,atWidth,d] at v ⊢ <;> exact ⟨by omega,v.2.1,by omega,by omega⟩

theorem half (r : Region h pos s (s+2) T)
    (w : ∀ a ∈ T, 5 ≤ width a) :
    T.length ≤ 2 ∧ (T.length = 2 → 3 ≤ total Account.cost T) := by
  have pairs := pair_geometry r
  have nearPair (a b : Account) (i : a ∈ T) (j : b ∈ T) : ¬ Gap pos 2 a b := by
    obtain ⟨_,_,_,_,k,l⟩ := r.1 _ i
    obtain ⟨_,_,_,_,m,n⟩ := r.1 _ j
    unfold Gap;omega
  have d : T.Pairwise (fun a b => width a ≠ width b ∧ 3 ≤ a.cost+b.cost) := by
    apply Pairwise.imp_of_mem _ pairs
    intro a b i j t
    obtain ⟨_,p,_⟩ := r.1 _ i
    obtain ⟨_,q,_⟩ := r.1 _ j
    have n := nearPair _ _ i j
    have e : width a ≠ width b := by
      intro eq
      have v := t.1 eq
      unfold Gap at v n
      omega
    have := t.2 n
    omega
  have bounds : ∀ a ∈ T, 5 ≤ width a ∧ width a ≤ 6 :=
    fun a m => ⟨w _ m,(r.1 _ m).2.1⟩
  match T with
  | [] | [_] => simp
  | [a,b] =>
    have := ((pairwise_cons.mp d).1 b (by simp)).2
    simp [total];omega
  | a::b::c::R =>
    obtain ⟨x,y⟩ := pairwise_cons.mp d
    have ab := (x b (by simp)).1
    have ac := (x c (by simp)).1
    have bc := ((pairwise_cons.mp y).1 c (by simp)).1
    have := bounds a (by simp)
    have := bounds b (by simp)
    have := bounds c (by simp)
    omega

theorem enough (r : Region h pos s (s+4) T) (m : cnt 5 T = 2) (n : cnt 6 T = 2) :
    6 ≤ total Account.cost T := by
  let f := fun a => decide (5 ≤ width a)
  let U := T.filter f
  have lt : U.length = 4 := by
    have e : U.length = cnt 5 T + cnt 6 T := by
      unfold U cnt
      have b : ∀ a ∈ T, width a ≤ 6 := fun a v => (r.1 a v).2.1
      clear r m n
      induction T with
      | nil => rfl
      | cons a T ih =>
        have v := b a (mem_cons_self ..)
        have k := ih (fun _ m => b _ (mem_cons_of_mem _ m))
        by_cases t : width a = 6
        · simp [f,atWidth,t] at k ⊢;omega
        by_cases j : width a = 5
        · simp [f,atWidth,j] at k ⊢;omega
        simp [f,atWidth,t,j,show ¬5 ≤ width a by omega] at k ⊢;omega
    omega
  let g := fun a => decide (pos a < s+2)
  have v := r.filter f
  have left : Region h pos s (s+2) (U.filter g) := by
    refine ⟨?_,(v.filter _).2⟩
    intro a m
    obtain ⟨ma,b⟩ := mem_filter.mp m
    obtain ⟨i,j,k,l,y,_⟩ := v.1 _ ma
    exact ⟨i,j,k,l,y,of_decide_eq_true b⟩
  have right : Region h pos (s+2) (s+2+2) (U.filter (fun a => !g a)) := by
    refine ⟨?_,(v.filter _).2⟩
    intro a m
    obtain ⟨ma,b⟩ := mem_filter.mp m
    obtain ⟨i,j,k,l,_,y⟩ := v.1 _ ma
    simp [g] at b
    exact ⟨i,j,k,l,b,y⟩
  have hi : ∀ a ∈ U, 5 ≤ width a := fun _ h => of_decide_eq_true (mem_filter.mp h).2
  have p := half left (fun _ z => hi _ (mem_filter.mp z).1)
  have q := half right (fun _ z => hi _ (mem_filter.mp z).1)
  have e := (filter_append_perm g U).length_eq
  rw [length_append] at e
  have ap (X Y : List Account) : total Account.cost (X++Y) =
      total Account.cost X + total Account.cost Y := by simp [total]
  rw [←total_perm _ (filter_append_perm f T),ap]
  change 6 ≤ total Account.cost U + _
  rw [←total_perm _ (filter_append_perm g U),ap]
  omega

theorem four_slots (r : Region h pos s (s+4) T) :
    175*T.length ≤ 13*letters T + 6*total Account.cost T + 51 := by
  obtain ⟨i,j,k⟩ := numbers r
  obtain ⟨a,b,c,d⟩ := counts (T:=T) (fun x m => ⟨(r.1 _ m).1,(r.1 _ m).2.1⟩)
  have := enough r
  by_cases v : 5 ≤ total Account.cost T
  · omega
  have f := light_separation r (k:=5) (by omega)
  by_cases w : 3 ≤ total Account.cost T
  · omega
  have g := light_separation r (k:=6) (by omega)
  omega
end Overlap.Stars
