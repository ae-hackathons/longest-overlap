import LengthEight.SixJoin
open List
namespace Overlap.Stars.Passage
variable {I L M : Bag} {a b v g x y z : W}

theorem middle (l : v.length = 6) (i : a.length = 2) (j : b.length = 2) :
    windows 7 (a++v++b) = [a++v,((a++v++b).drop 1).take 8,v++b] ∧
    ((a++v++b).take 8 = a++v) ∧ ((a++v++b).drop 2).take 8 = v++b ∧
    v <:+: ((a++v++b).drop 1).take 8 := by
  have e : (a++v++b).take 8 = a++v := by
    simpa only [show (a++v).length = 8 by simp [i,l]] using take_left (l₁:=a++v) (l₂:=b)
  have f : ((a++v++b).drop 2).take 8 = v++b := by
    rw [append_assoc,←i,drop_left,take_of_length_le (by simp [l,j])]
  refine ⟨?_,e,f,?_⟩
  · rw [windows,show (a++v++b).length = 10 by simp [l,i,j]]
    change [((a++v++b).drop 0).take 8,_,((a++v++b).drop 2).take 8] = _
    rw [drop_zero,e,f]
  rw [append_assoc,drop_append_of_le_length (by omega),take_append,
    take_of_length_le (by simp [i]),show 8-(a.drop 1).length = 7 by simp [i],
    take_append,take_of_length_le (by omega),←append_assoc]
  exact ⟨_,_,rfl⟩

theorem lower_max (p : Both 7 (a++v++b) x) (i : Both 6 (a++v) x)
    (j : Both 6 (v++b) x) (l : (a++v).length = 8) (m : (v++b).length = 8) :
    Both 6 (a++v++b) x := by
  constructor
  · intro z s t
    have := p.1 z s t
    have f : v++b <:+ a++v++b := by rw [append_assoc];exact suffix_append ..
    rcases suffix_or_suffix_of_suffix s f with q|q
    · exact j.1 _ q t
    have := q.length_le
    omega
  intro z s t
  have := p.2 z s t
  rcases prefix_or_prefix_of_prefix t (prefix_append (a++v) b) with q|q
  · exact i.2 _ s q
  have := q.length_le
  omega

theorem join_state (s : State I ((a++v)::(v++b)::L)) (l : v.length = 6) :
    State I ((a++v++b)::L) := by
  have nd := s.clean
  simp only [Clean,flatMap_cons,nodup_append] at nd
  obtain ⟨_,⟨_,n,ny⟩,nx⟩ := nd
  have x := s.tiles _ (mem_cons_self ..)
  have y := s.tiles _ (mem_cons_of_mem _ (mem_cons_self ..))
  obtain ⟨mx,my⟩ := pairwise_cons.mp s.m
  obtain ⟨mz,mt⟩ := pairwise_cons.mp my
  have no : ¬CommonEdge (a++v) (v++b) := by
    rintro ⟨e,i,j⟩
    exact nx _ i _ (mem_append_left _ j) rfl
  have o := close_opposite x.1 y.1
    ⟨v,by omega,(suffix_append ..).isInfix,(prefix_append ..).isInfix⟩ no (mx _ (mem_cons_self ..))
  have i : a.length = 2 := by have := o.lx;rw [length_append] at this;omega
  have j : b.length = 2 := by have := o.ly;rw [length_append] at this;omega
  have ax := tile_at8 x o.lx
  have by' := tile_at8 y o.ly
  obtain ⟨e,h,t,u⟩ := middle l i j
  have len : (a++v++b).length = 10 := by simp [i,j,l]
  have cyc := periodic_join o.px o.py i l j
  have dif : (a++v++b).take 8 ≠ ((a++v++b).drop 2).take 8 := by
    rw [h,t]
    intro eq
    exact no ⟨a++v,win_iff.mpr ⟨o.lx,⟨[],[],by simp⟩⟩,win_iff.mpr ⟨o.lx,⟨[],[],by simp [eq]⟩⟩⟩
  obtain ⟨new,three⟩ := sound10 cyc len dif
  have clean : Clean 7 ((a++v++b)::L) := by
    unfold Clean
    rw [flatMap_cons,nodup_append]
    refine ⟨new,n,?_⟩
    rintro w r _ m rfl
    rw [e] at r
    simp only [mem_cons,not_mem_nil,or_false] at r
    rcases r with rfl|rfl|rfl
    · exact nx _ (win_iff.mpr ⟨o.lx,⟨[],[],by simp⟩⟩) _ (mem_append_right _ m) rfl
    · obtain ⟨w,k,f⟩ := mem_flatMap.mp m
      apply separate x.1 (s.tiles _ (by simp [k] : w ∈ _)).1 o _ _
        (mx _ (mem_cons_of_mem _ k)) ⟨v,by omega,(suffix_append ..).isInfix,u.trans (win_iff.mp f).2⟩
      · rintro ⟨z,r,s⟩
        exact nx _ r _ (mem_append_right _ (mem_flatMap.mpr ⟨_,k,s⟩)) rfl
      rintro ⟨z,r,s⟩
      exact ny _ r _ (mem_flatMap.mpr ⟨_,k,s⟩) rfl
    exact ny _ (win_iff.mpr ⟨o.ly,⟨[],[],by simp⟩⟩) _ m rfl
  refine ⟨clean,?_,?_,?_⟩
  · intro w m
    obtain ⟨z,r,k⟩ := mem_flatMap.mp (s.covers m)
    apply mem_flatMap.mpr
    rcases mem_cons.mp r with rfl|r
    · exact ⟨_,mem_cons_self ..,win_iff.mpr ⟨(win_iff.mp k).1,(win_iff.mp k).2.trans (prefix_append ..).isInfix⟩⟩
    rcases mem_cons.mp r with rfl|r
    · exact ⟨_,mem_cons_self ..,win_iff.mpr ⟨(win_iff.mp k).1,(win_iff.mp k).2.trans
        (by rw [append_assoc];exact (suffix_append ..).isInfix)⟩⟩
    exact ⟨_,mem_cons_of_mem _ r,k⟩
  · intro w k
    rcases mem_cons.mp k with rfl|k
    · refine ⟨⟨by omega,new,4,.inr rfl,cyc⟩,?_⟩
      rintro d (rfl|rfl) p
      · contradiction
      unfold real
      rw [e,len]
      simp [ax,by',amount,filter_cons]
      split <;> simp
    exact s.tiles _ (by simp [k])
  apply pairwise_cons.mpr
  exact ⟨fun w k => lower_max ((pairwise_cons.mp clean.maximal).1 _ k)
    (mx _ (mem_cons_of_mem _ k)) (mz _ k) o.lx o.ly,mt⟩

theorem phase (run : Run L M) (s : State I L) :
    State I M ∨ ∃ J, State I J ∧ MaxAt 5 J ∧ Run J M := by
  induction run with
  | reorder p =>
    have q := p.flatMap_right (windows 7)
    left
    exact ⟨q.nodup_iff.mp s.clean,fun _ m => q.mem_iff.mp (s.covers m),
      fun _ m => s.tiles _ (p.mem_iff.mpr m),(p.pairwise_iff (fun t => ⟨t.2,t.1⟩)).mp s.m⟩
  | trans _ t ih jh =>
    rcases ih s with r|⟨J,f,m,h⟩
    · exact jh r
    exact .inr ⟨J,f,m,.trans h t⟩
  | join a v b L m =>
    have := ((pairwise_cons.mp s.m).1 _ (mem_cons_self ..)).1 v (suffix_append ..) (prefix_append ..)
    by_cases k : v.length = 6
    · exact .inl (join_state s k)
    refine .inr ⟨_,s,?_,.join a v b L m⟩
    apply Pairwise.imp _ m
    intro i j f
    exact ⟨fun _ l r => Nat.le_trans (f.1 _ l r) (by omega),fun _ l r => Nat.le_trans (f.2 _ l r) (by omega)⟩

theorem split_regular (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (reg : ∀ x ∈ I, Regular x) (run : Run I [g]) :
    ∃ L, State I L ∧ MaxAt 5 L ∧ Run L [g] := by
  obtain ⟨L,r,t⟩ := split_any nd u run
  rcases phase t (initial_state nd r reg) with h|h
  · exact ⟨_,h,pairwise_singleton ..,.reorder (Perm.refl _)⟩
  exact h
end Overlap.Stars.Passage
