import LengthEight.ManySix
open List
namespace Overlap.Stars
open Cuts
set_option maxHeartbeats 600000

variable {h a : Account} {T U : List Account} {L M H I : Bag} {m n : Nat} {g opt : W}

theorem financed {m : Nat} (p : Paid T 0) : Estimate m T := by
  unfold Estimate Paid
  unfold Paid at p
  omega

theorem attachments (p : Pair4 h.word a.word) (nd : (windows 7 h.word).Nodup)
    (s : (h::a::T).Pairwise Safe) (t : ∀ b ∈ T, Leg h.word b.word) :
    ∃ m, Marked m h.word ∧ Estimate m (h::a::T) := by
  obtain ⟨m,j,k⟩ := Cuts.normalize p nd
  refine ⟨m,j,?_⟩
  let f := fun b : Account => decide (b.cost = 0)
  let A := T.filter f
  let B := T.filter (fun b => !f b)
  have perm : (h::a::A++B).Perm (h::a::T) :=
    (filter_append_perm f T).cons a |>.cons h
  have sa := (pairwise_append.mp ((perm.pairwise_iff Safe.symm).mpr s)).1
  have ta : ∀ b ∈ A, Leg h.word b.word ∧ b.cost = 0 := by
    intro b e
    obtain ⟨i,o⟩ := mem_filter.mp e
    exact ⟨t b i,of_decide_eq_true o⟩
  have tb : ∀ b ∈ B, Leg h.word b.word ∧ 1 ≤ b.cost := by
    intro b e
    obtain ⟨i,o⟩ := mem_filter.mp e
    simp [f] at o
    exact ⟨t b i,by omega⟩
  have payB : Paid B 0 := by
    suffices ∀ D : List Account, (∀ b ∈ D, Leg h.word b.word ∧ 1 ≤ b.cost) → Paid D 0 from this B tb
    intro D
    induction D with
    | nil => intro; simp [Paid]
    | cons b D ih =>
      intro z
      have u := z _ (mem_cons_self ..)
      have v := ih (fun b e => z _ (mem_cons_of_mem _ e))
      have b₁ := u.1.1
      simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at v ⊢
      omega
  apply Estimate.perm _ perm
  refine Estimate.append ?_ (financed payB)
  have z := p.1
  have w := p.2.1
  have aux : ∀ D : List Account, (∀ b ∈ D, Leg h.word b.word ∧ b.cost = 0) →
      (h::a::D).Pairwise Safe → Estimate m (h::a::D) := by
    intro D tD sD
    match D with
    | [] =>
      have i := incident p.2.2 ((pairwise_cons.mp sD).1 a (mem_cons_self ..))
      apply financed
      simp [Paid,letters,total,z,w]
      omega
    | [b] =>
      have e := (tD _ (mem_cons_self ..)).1
      have u := exceptional ⟨p,e⟩ (k _ e.1 e.2) sD
      unfold Estimate Paid
      unfold Paid at u
      omega
    | b::c::D =>
      have u := free_cost p nd sD tD (by simp)
      have l : ∀ E : List Account, (∀ b ∈ E, Leg h.word b.word ∧ b.cost = 0) →
          letters E = 13*E.length := by
        intro E
        induction E with
        | nil => intro; rfl
        | cons b E ih =>
          intro g
          have v := (g _ (mem_cons_self ..)).1.1
          have j := ih (fun _ e => g _ (mem_cons_of_mem _ e))
          simp only [letters,total,map_cons,sum_cons,length_cons] at j ⊢
          omega
      have e := l _ tD
      apply financed
      simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at e u ⊢
      omega
  exact aux A ta sa

/-- Hosts form a connected graph. Each has one four-step loop
    and any number of six-step loops. All contacts are on the host. -/
inductive Cluster : Bag → Bag → Prop where
  | single {x y : W} {B : Bag} (p : Pair4 x y) (t : ∀ b ∈ B, Leg x b) :
      Cluster (x::y::B) [x]
  | glue {L M H K : Bag} {x y : W}
      (p : Cluster L H) (q : Cluster M K)
      (l : x ∈ H) (r : y ∈ K) (t : Meets x y) : Cluster (L++M) (H++K)
  | reorder {L M H : Bag} (p : L.Perm M) (q : Cluster L H) : Cluster M H

theorem cluster_cost (t : Cluster L H) (nd : Clean 7 L)
    (e : T.map Account.word = L) (s : T.Pairwise Safe) :
    ∃ m, (∀ h ∈ H, Marked m h) ∧ Estimate m T := by
  induction t generalizing T with
  | single p t =>
    unfold Clean at nd
    rw [flatMap_cons,nodup_append] at nd
    match T with
    | [] | [_] => simp at e
    | h::a::T =>
      simp only [map_cons,cons.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      obtain ⟨m,k,r⟩ := attachments p nd.1 s (fun b e => t _ (mem_map_of_mem e))
      exact ⟨m,by simpa using k,r⟩
  | glue _ _ l r j i k =>
    obtain ⟨A,B,rfl,g,f⟩ := split_words e
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨a,b,_⟩ := pairwise_append.mp s
    obtain ⟨m,x,u⟩ := i nd.1 g a
    obtain ⟨n,y,v⟩ := k nd.2.1 f b
    obtain rfl := mark_agrees j (x _ l) (y _ r)
    exact ⟨m,fun h e => (mem_append.mp e).elim (x h) (y h),u.append v⟩
  | reorder p _ ih =>
    obtain ⟨A,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    obtain ⟨m,x,b⟩ := ih ((p.flatMap_right (windows 7)).nodup_iff.mpr nd)
      f ((q.pairwise_iff Safe.symm).mpr s)
    exact ⟨m,x,b.perm q⟩

theorem cluster_bound (t : Cluster L H) (d : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*g.length + 169 ≤ 25*opt.length := by
  obtain ⟨T,e,u,y,lim⟩ := traceEnds run
  obtain ⟨_,_,a⟩ := cluster_cost t (d.2.nodup_iff.mp nd) e u
  have b := a.paid lim
  have z := letters_eq e
  have v := shortfall d nd c
  have l : T.length = L.length := by rw [←e,length_map]
  unfold Paid at b
  unfold letters at b z
  omega
end Overlap.Stars
