import LengthEight.Rim
open List
namespace Overlap.Stars
variable {h g opt : W} {T : List Account} {L M I : Bag} {n m : Nat}

/-- A structural certificate. The components may interleave in the greedy run. -/
inductive Forest : Bag → Nat → Prop where
  | star {h : W} {L : Bag} (p : Star h L) (len : 11 ≤ h.length) : Forest (h::L) (84-(h.length-7)/4)
  | rim {h : W} {L : Bag} {tax : W → Nat} (r : Rim tax h L) : Forest (h::L) (84+pay tax L)
  | certified {L : Bag} (c : Classified L) : Forest L 0
  | solo (w : W) : Forest [w] (175 - 13*w.length)
  | pair (a b : W) (meet : Meets a b) :
      Forest [a,b] (350 - (13*(a.length+b.length)+6*(28-(a.length+b.length))))
  | append {L M : Bag} {m n : Nat} (left : Forest L m) (right : Forest M n) : Forest (L++M) (m+n)
  | reorder {L M : Bag} {m : Nat} (p : L.Perm M) (left : Forest L m) : Forest M m

theorem split_words (e : T.map Account.word = L++M) :
    ∃ A B : List Account, T = A++B ∧ A.map Account.word = L ∧ B.map Account.word = M := by
  refine ⟨T.take L.length,T.drop L.length,(take_append_drop ..).symm,?_,?_⟩
  · rw [map_take,e,take_left]
  rw [map_drop,e,drop_left]

theorem forest_cost (p : Forest L n) (nd : Clean 7 L)
    (e : T.map Account.word = L) (u : T.Pairwise Safe) : Paid T n := by
  induction p generalizing T with
  | star a b => exact round_star a b nd e u
  | rim r => exact rim_cost r nd e u
  | certified c =>
    have := c.funded T e u
    unfold Paid
    omega
  | solo w =>
    have f := letters_eq e
    have q := congrArg length e
    simp at f q
    unfold Paid
    omega
  | pair a b meet =>
    match T with
    | [] | [_] | _::_::_::_ => simp at e
    | [x,y] =>
      simp only [map_cons,map_nil,cons.injEq] at e
      obtain ⟨rfl,rfl,_⟩ := e
      have t := incident meet ((pairwise_cons.mp u).1 y (mem_cons_self ..))
      simp [Paid,letters,total]
      omega
  | append _ _ i j =>
    obtain ⟨A,B,rfl,g,f⟩ := split_words e
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨a,b,_⟩ := pairwise_append.mp u
    exact (i nd.1 g a).append (j nd.2.1 f b)
  | reorder p _ ih =>
    obtain ⟨A,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    have k := (p.flatMap_right (windows 7)).nodup_iff.mpr nd
    exact (ih k f ((q.pairwise_iff Safe.symm).mpr u)).perm q

theorem forest_bound (p : Forest L n) (r : Ready I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*g.length + 175 ≤ 25*opt.length + n := by
  obtain ⟨T,e,u,y⟩ := ledger run
  have b := forest_cost p (r.1.2.nodup_iff.mp nd) e u
  have z := letters_eq e
  have v := shortfall r.1 nd c
  have l : T.length = L.length := by rw [←e,length_map]
  unfold Paid at b
  unfold letters at b z
  omega

theorem two_stars {k : W} (a : Star h L) (b : Star k M)
    (u : 11 ≤ h.length) (v : 11 ≤ k.length)
    (nd : Clean 7 ((h::L)++(k::M)))
    (c : Covers (((h::L)++(k::M)).flatMap (windows 7)) opt)
    (run : Run ((h::L)++(k::M)) [g]) : 12*g.length + 7 ≤ 25*opt.length := by
  obtain ⟨T,e,s,y⟩ := ledger run
  have d := forest_cost (.append (.star a u) (.star b v)) nd e s
  have z := letters_eq e
  have l := congrArg length e
  rw [length_map] at l
  have long : ∀ x ∈ (h::L)++(k::M), 7 < x.length := by
    intro x m
    rcases mem_append.mp m with ml|mr
    · rcases mem_cons.mp ml with rfl|ml
      · omega
      have := (a.2 x ml).1
      omega
    rcases mem_cons.mp mr with rfl|mr
    · omega
    have := (b.2 x mr).1
    omega
  have w := shortfall ⟨long,Perm.refl _⟩ nd c
  have q := (c _ (mem_flatMap.mpr ⟨h,by simp,(win_ne a.1).choose_spec⟩)).length_le
  have := (win_iff.mp (win_ne a.1).choose_spec).1
  unfold Paid at d
  unfold letters at d z
  omega
end Overlap.Stars
