import LengthEight.Cluster
open List
namespace Overlap.Stars

variable {T U : List Account} {L M I : Bag} {m n : Nat} {g opt : W}
  {F : Labels} {C : Classes}

theorem limited_append (l : Limited (T++U)) : Limited T ∧ Limited U := by
  constructor <;> intro v <;> specialize l v <;>
    simp only [total,map_append,sum_append] at l ⊢ <;> omega

theorem limited_perm (l : Limited T) (q : T.Perm U) : Limited U := by
  intro v
  rw [←total_perm _ q,←total_perm _ q]
  exact l v

inductive Network : Bag → Nat → Prop where
  | component {L H : Bag} (p : Cluster L H) : Network L 6
  | forest {L : Bag} {n : Nat} (p : Forest L n) : Network L n
  | append {L M : Bag} {n m : Nat} (p : Network L n) (q : Network M m) : Network (L++M) (n+m)
  | reorder {L M : Bag} {n : Nat} (p : L.Perm M) (q : Network L n) : Network M n

theorem network_cost (p : Network L n) (nd : Clean 7 L)
    (e : T.map Account.word = L) (s : T.Pairwise Safe) (l : Limited T) : Paid T n := by
  induction p generalizing T with
  | component p =>
    obtain ⟨_,_,k⟩ := cluster_cost p nd e s
    exact k.paid l
  | forest p => exact forest_cost p nd e s
  | append _ _ i j =>
    obtain ⟨A,B,rfl,g,f⟩ := split_words e
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨a,b,_⟩ := pairwise_append.mp s
    obtain ⟨u,v⟩ := limited_append l
    exact (i nd.1 g a u).append (j nd.2.1 f b v)
  | reorder p _ ih =>
    obtain ⟨A,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    have k := (p.flatMap_right (windows 7)).nodup_iff.mpr nd
    exact (ih k f ((q.pairwise_iff Safe.symm).mpr s) (limited_perm l q.symm)).perm q

theorem network_bound (p : Network L n) (d : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*g.length + 175 ≤ 25*opt.length + n := by
  obtain ⟨T,e,u,y,lim⟩ := traceEnds run
  have b := network_cost p (d.2.nodup_iff.mp nd) e u lim
  have z := letters_eq e
  have v := shortfall d nd c
  have l : T.length = L.length := by rw [←e,length_map]
  unfold Paid at b
  unfold letters at b z
  omega

theorem network_levels (nd : I.Nodup) (d : Decomp I L) (run : Run L [g])
    (c : Covers I opt) (r : Respects I F) (e : Present I F C) (p : Network L n) :
    12*g.length + 25*levels C 7 ≤ 25*opt.length + n := by
  have u : ∀ x ∈ I, x.length = 8 := by
    intro x m
    obtain ⟨_,_,j⟩ := mem_flatMap.mp (d.2.mem_iff.mp m)
    exact (win_iff.mp j).1
  obtain ⟨T,f,s,b,l⟩ := traceEnds run
  have v := multilevel nd u r e c
  have k := network_cost p (d.2.nodup_iff.mp nd) f s l
  have m := window_sum (L:=L) (fun w j => Nat.le_of_lt (d.1 w j))
  rw [←d.2.length_eq] at m
  have h := letters_eq f
  have len : T.length=L.length := by rw [←f,length_map]
  unfold Paid at k
  unfold letters at k h
  omega

def Admissible (I : Bag) := ∀ L, Ready I L →
  (¬ TinyOpen I ∧ Classified (L.filter looped)) ∨
  ∃ n, Network L n ∧ (n ≤ 175 ∨ ∃ F C, Respects I F ∧ Present I F C ∧ n ≤ 25*levels C 7)

theorem extend_separated (a : Separated I) : Admissible I := by
  intro L r
  rcases a L r with b|⟨n,f,t⟩
  · exact .inl b
  exact .inr ⟨n,.forest f,t⟩

theorem admissible_exact : Exact8 Admissible 25 12 := by
  apply Eight.sharp_class
  · intro r _ L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  have z := long_opt run u c
  rcases s L r with ⟨no,b⟩|⟨n,f,m⟩
  · have := combined r t nd c z (automatic r nd no) b.funded
    omega
  rcases m with m|⟨F,C,x,y,h⟩
  · have := network_bound f r.1 nd c z t
    omega
  have := network_levels nd r.1 t c x y f
  omega

theorem necessary_network (h : Beats I opt g) (a : Ready I L) (run : Run L [g])
    (p : Network L n) (r : Respects I F) (e : Present I F C) :
    25*levels C 7 < n ∧ 175 < n := by
  have t := network_levels h.1 a.1 run h.2.2.1 r e p
  have k := network_bound p a.1 h.1 h.2.2.1 (long_opt h.2.2.2.1 h.2.1 h.2.2.1) run
  have := h.2.2.2.2
  omega
theorem cluster_six {H : Bag} (p : Cluster L H) (d : Decomp I L) (nd : I.Nodup)
    (run : Run L [g]) : 12*g.length ≤ 25*I.length + 6 := by
  obtain ⟨T,e,u,y,lim⟩ := traceEnds run
  have b := network_cost (.component p) (d.2.nodup_iff.mp nd) e u lim
  have z := letters_eq e
  have v := window_sum (L:=L) (fun _ h => Nat.le_of_lt (d.1 _ h))
  rw [←d.2.length_eq] at v
  have l : T.length = L.length := by rw [←e,length_map]
  unfold Paid at b
  unfold letters at b z
  omega

open ExampleStar in
theorem cluster_sharp :
    Cluster [ExampleStar.H,ExampleStar.A,ExampleStar.B] [ExampleStar.H] ∧ ExampleStar.I.Nodup ∧
    Decomp ExampleStar.I [ExampleStar.H,ExampleStar.A,ExampleStar.B] ∧ Run [ExampleStar.H,ExampleStar.A,ExampleStar.B] [G] ∧
    Covers ExampleStar.I ExampleStar.U ∧ 12*G.length = 25*ExampleStar.I.length + 6 ∧
    12*G.length + 169 = 25*ExampleStar.U.length := by
  have rev {x y : W} (t : Meets x y) : Meets y x := by
    obtain ⟨a,b,v,l,c,d⟩ := t
    exact ⟨b,a,v,l,d,c⟩
  have x := example_star.2 ExampleStar.A (by simp)
  have y := example_star.2 ExampleStar.B (by simp)
  refine ⟨.single ⟨rfl,rfl,rev x.2.2⟩ ?_,ExampleStar.clean,ExampleStar.decomp,residual,
    local_obstruction.2.2.2.2.1,rfl,rfl⟩
  intro b e
  obtain rfl := mem_singleton.mp e
  exact ⟨rfl,rev y.2.2⟩

end Overlap.Stars
