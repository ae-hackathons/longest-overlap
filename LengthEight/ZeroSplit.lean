import LengthEight.PairGreedy
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I A B L M : Bag} {g a b x y v : W} {d n : Nat}

def Cross (A B : Bag) := ∀ x ∈ A, ∀ y ∈ B, Both 0 x y
theorem Cross.flip (c : Cross A B) : Cross B A := fun _ j _ i =>
  ⟨(c _ i _ j).2,(c _ i _ j).1⟩

theorem move_max (m : MaxAt d A) (p : A.Perm B) : MaxAt d B :=
  (p.pairwise_iff (fun h => ⟨h.2,h.1⟩)).mp m

theorem zero_finish (m : MaxAt 0 A) (h : A ≠ []) :
    ∃ w : W, Run A [w] ∧ w.length = pay length A := by
  generalize q : A.length = n
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    subst n
    match A with
    | [] => contradiction
    | [x] => exact ⟨x,.reorder (.refl _),by simp [pay]⟩
    | x::y::L =>
      have t := Run.join x [] y L
      have k := max_next (a:=x) (v:=[]) (b:=y) (L:=L)
      simp only [length_nil,append_nil,nil_append] at k t
      obtain ⟨w,e,r⟩ := ih _ (by simp : ((x++y)::L).length < (x::y::L).length) (k m) (by simp) rfl
      exact ⟨w,.trans (t m) e,by simp [pay] at r ⊢;omega⟩

theorem keep_cross (p : Both 0 (a++v) x) (q : Both 0 (v++b) x) : Both 0 (a++v++b) x := by
  constructor
  · intro z s r
    have t : v++b <:+ a++v++b := by rw [append_assoc];exact suffix_append ..
    rcases suffix_or_suffix_of_suffix s t with j|⟨u,rfl⟩
    · exact q.1 _ j r
    obtain ⟨w,e⟩ := s
    rw [←append_assoc] at r ⊢
    rw [←append_assoc,←append_assoc] at e
    have f : u++v <:+ a++v := ⟨w,by rw [←append_assoc];exact append_cancel_right e⟩
    have := p.1 _ f ((prefix_append ..).trans r)
    rw [length_append] at this
    have : u=[] := length_eq_zero_iff.mp (by omega)
    subst u
    exact q.1 _ (suffix_refl _) r
  intro z s r
  rcases prefix_or_prefix_of_prefix r (prefix_append (a++v) b) with j|⟨u,rfl⟩
  · exact p.2 _ s j
  obtain ⟨w,e⟩ := r
  rw [append_assoc] at s
  rw [append_assoc,append_assoc,append_assoc] at e
  have f : v++u <+: v++b := ⟨w,by rw [append_assoc];exact append_cancel_left e⟩
  have := q.2 _ ((suffix_append ..).trans s) f
  rw [length_append] at this
  have : u=[] := length_eq_zero_iff.mp (by omega)
  subst u
  simp only [append_nil] at s ⊢
  exact p.2 _ s (prefix_refl _)

def Ends (A B : Bag) (n : Nat) := ∃ g h : W, Run A [g] ∧ Run B [h] ∧ g.length+h.length=n

def SplitAt (n : Nat) (I : Bag) :=
  (MaxAt 0 I → pay length I = n) ∧
  ∀ A B, I.Perm (A++B) → A ≠ [] → B ≠ [] → Cross A B → Ends A B n

theorem left_join (m : MaxAt v.length ((a++v)::(v++b)::L))
    (r : SplitAt n ((a++v++b)::L)) (p : ((a++v)::(v++b)::L).Perm (A++B))
    (c : Cross A B) (i : a++v ∈ A) (j : v++b ∈ A) (e : B ≠ []) (l : 0 < v.length) :
    Ends A B n := by
  have k : v++b ∈ A.erase (a++v) := by
    have t : ((v++b)::L).Perm (A.erase (a++v) ++ B) :=
      (p.trans ((perm_cons_erase i).append_right B)).cons_inv
    rcases mem_append.mp (t.mem_iff.mp (mem_cons_self ..)) with f|f
    · exact f
    have := (c _ i _ f).1 v (suffix_append ..) (prefix_append ..)
    omega
  let R := (A.erase (a++v)).erase (v++b)
  have q : A.Perm ((a++v)::(v++b)::R) := (perm_cons_erase i).trans ((perm_cons_erase k).cons _)
  have t := p.trans (q.append_right B)
  have u : L.Perm (R++B) := t.cons_inv.cons_inv
  have mx := (pairwise_append.mp (move_max m t)).1
  have cross : Cross ((a++v++b)::R) B := by
    intro w f y g
    rcases mem_cons.mp f with rfl|f
    · exact keep_cross (c _ i _ g) (c _ j _ g)
    exact c _ (erase_subset (erase_subset f)) _ g
  obtain ⟨g,h,s,t,w⟩ := r.2 _ B (u.cons _) (by simp) e cross
  exact ⟨g,h,.trans (.reorder q) (.trans (.join a v b R mx) s),t,w⟩
theorem zero_split (m : MaxAt 0 I) (p : I.Perm (A++B)) (a : A ≠ []) (b : B ≠ []) :
    Ends A B (pay length I) := by
  obtain ⟨f,h,_⟩ := pairwise_append.mp (move_max m p)
  obtain ⟨x,r,u⟩ := zero_finish f a
  obtain ⟨y,s,v⟩ := zero_finish h b
  exact ⟨x,y,r,s,by rw [pay_perm p,u,v];simp [pay]⟩

theorem split_back (t : Run I L) (r : SplitAt n L) : SplitAt n I := by
  induction t with
  | trans _ _ i j => exact i (j r)
  | reorder p =>
    exact ⟨fun m => (pay_perm p).trans (r.1 (move_max m p)),
      fun _ _ q => r.2 _ _ (p.symm.trans q)⟩
  | join a v b L m =>
    by_cases e : v.length = 0
    · have h := r.1 (e ▸ max_next m)
      have z : pay length ((a++v)::(v++b)::L) = n := by simp [pay,e] at h ⊢;omega
      refine ⟨fun _ => z,?_⟩
      intro A B p f g _
      rw [←z]
      exact zero_split (e ▸ m) p f g
    have k : 0 < v.length := by omega
    constructor
    · intro f
      have t := (pairwise_cons.mp f).1 _ (mem_cons_self ..)
      have := t.1 v (suffix_append ..) (prefix_append ..)
      omega
    intro A B p f g c
    have x := mem_append.mp (p.mem_iff.mp (mem_cons_self ..))
    have y := mem_append.mp (p.mem_iff.mp (mem_cons_of_mem _ (mem_cons_self ..)))
    rcases x with i|i <;> rcases y with j|j
    · exact left_join m r p c i j g k
    · have := (c _ i _ j).1 v (suffix_append ..) (prefix_append ..);omega
    · have := (c.flip _ i _ j).1 v (suffix_append ..) (prefix_append ..);omega
    obtain ⟨x,y,s,t,l⟩ := left_join m r (p.trans perm_append_comm) c.flip i j f k
    exact ⟨y,x,t,s,by omega⟩

theorem greedy_split (t : Run I [g]) (p : I.Perm (A++B)) (a : A ≠ []) (b : B ≠ [])
    (c : Cross A B) : Ends A B g.length := by
  have u : SplitAt g.length [g] := by
    refine ⟨fun _ => by simp [pay],?_⟩
    intro X Y q h k _
    have := q.length_eq
    have := length_pos_iff.mpr h
    have := length_pos_iff.mpr k
    simp only [length_cons,length_nil,length_append] at *
    omega
  exact (split_back t u).2 A B p a b c
end Overlap.Ordered
