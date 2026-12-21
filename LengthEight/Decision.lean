import LengthEight.Forest
open List
namespace Overlap.Stars
variable {h g opt : W} {L M I : Bag} {n m : Nat}

def Attachments (h : W) (L : Bag) :=
  13 ≤ h.length ∧ ClosedAt 7 h ∧ ∀ w ∈ L, 8 ≤ w.length ∧ w.length ≤ 13 ∧ Meets w h

theorem rim_of (e : Attachments h L) {tax : W → Nat}
    (u : ∀ x ∈ L, ∀ y ∈ L, ∀ d, Allows tax x y d) : Rim tax h L := by
  obtain ⟨l,c,v⟩ := e
  refine ⟨l,c,place h,?_,?_⟩
  · intro w m
    obtain ⟨a,b,q⟩ := v w m
    obtain ⟨i,j⟩ := position q (by omega)
    exact ⟨a,b,q.1,i,by omega⟩
  intro x a y b _ _
  exact ⟨u x a y b _,u y b x a _⟩

theorem flat_charge (L : Bag) (k : Nat) : pay (fun _ => k) L = L.length*k := by
  induction L with
  | nil => simp [pay]
  | cons a L ih =>
    simp only [pay,map_cons,sum_cons,length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

theorem any_mix (e : Attachments h L) : Forest (h::L) (84+L.length*13) := by
  rw [←flat_charge]
  exact .rim (rim_of e (fun _ _ _ _ _ _ => by decide))

theorem tiny (e : Attachments h L) (u : ∀ w ∈ L, w.length ≤ 10) : Forest (h::L) 84 := by
  have p : Rim (fun _ => 0) h L := by
    apply rim_of e
    intro x a y b d
    have := u x a
    have := u y b
    unfold Allows Crowded
    omega
  have f := Forest.rim p
  rwa [flat_charge,Nat.mul_zero,Nat.add_zero] at f

theorem covers_bound (p : Forest L n) (nd : Clean 7 L) (long : ∀ w ∈ L, 7 < w.length)
    (c : Covers (L.flatMap (windows 7)) opt) (run : Run L [g]) :
    12*g.length + 175 ≤ 25*opt.length + n := by
  obtain ⟨T,e,u,y⟩ := ledger run
  have r := forest_cost p nd e u
  have v := shortfall ⟨long,Perm.refl _⟩ nd c
  have z := letters_eq e
  have l : T.length = L.length := by rw [←e,length_map]
  have pos : 7 ≤ opt.length := by
    apply long_opt (reassemble nd ⟨long,Perm.refl _⟩ run) _ c
    intro w m
    obtain ⟨_,_,j⟩ := mem_flatMap.mp m
    exact (win_iff.mp j).1
  unfold Paid at r
  unfold letters at z r
  omega

theorem Attachments.long (e : Attachments h L) : ∀ w ∈ h::L, 7 < w.length := by
  intro w m
  rcases mem_cons.mp m with rfl|m
  · have := e.1;omega
  have := (e.2.2 _ m).1;omega

theorem seven_attachments (e : Attachments h L) (l : L.length ≤ 7)
    (nd : Clean 7 (h::L)) (c : Covers ((h::L).flatMap (windows 7)) opt)
    (run : Run (h::L) [g]) : 12*g.length ≤ 25*opt.length := by
  have := covers_bound (any_mix e) nd e.long c run
  omega

theorem two_tiny {k : W} (a : Attachments h L) (b : Attachments k M)
    (u : ∀ w ∈ L, w.length ≤ 10) (v : ∀ w ∈ M, w.length ≤ 10)
    (nd : Clean 7 ((h::L)++(k::M))) (c : Covers (((h::L)++(k::M)).flatMap (windows 7)) opt)
    (run : Run ((h::L)++(k::M)) [g]) : 12*g.length + 7 ≤ 25*opt.length := by
  have l : ∀ w ∈ (h::L)++(k::M), 7 < w.length := by
    intro w m
    exact (mem_append.mp m).elim (a.long w) (b.long w)
  have := covers_bound (.append (tiny a u) (tiny b v)) nd l c run
  omega

def Protected (I : Bag) := ∀ L, Ready I L →
  (¬ TinyOpen I ∧ Classified (L.filter looped)) ∨ ∃ n ≤ 175, Forest L n

theorem protected_exact : Exact8 Protected 25 12 := by
  apply Eight.sharp_class
  · intro r _ L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u h c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  have z := long_opt run u c
  rcases h L r with ⟨no,b⟩|⟨n,hn,f⟩
  · have := combined r t nd c z (automatic r nd no) b.funded
    omega
  have := forest_bound f r nd c z t
  omega

theorem necessary (b : Beats I opt g) (r : Ready I L) (t : Run L [g]) (f : Forest L n) :
    175 < n := by
  obtain ⟨nd,u,c,run,h⟩ := b
  have := forest_bound f r nd c (long_opt run u c) t
  omega

theorem required_mix (b : Beats I opt g) (r : Ready I (h::L))
    (t : Run (h::L) [g]) (e : Attachments h L) :
    8 ≤ L.length ∧ (∃ x ∈ L, x.length ≤ 10) ∧ (∃ y ∈ L, 11 ≤ y.length) ∧
      (∀ tax, Rim tax h L → 91 < pay tax L) := by
  have z := necessary b r t (any_mix e)
  refine ⟨by omega,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    have v : Star h L := by
      refine ⟨Nat.lt_of_lt_of_le (by decide) e.1,?_⟩
      intro x m
      exact ⟨Nat.lt_of_not_ge (fun u => no ⟨x,m,u⟩), (e.2.2 _ m).2⟩
    have := necessary b r t (.star v (Nat.le_trans (by decide) e.1))
    omega
  · apply Classical.byContradiction
    intro no
    have := necessary b r t (tiny e (fun y m => by have v : ¬11 ≤ y.length := fun u => no ⟨y,m,u⟩;omega))
    omega
  intro tax k
  have := necessary b r t (.rim k)
  omega
end Overlap.Stars
