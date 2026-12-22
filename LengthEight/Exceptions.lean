import LengthEight.Frontier
open List
namespace Overlap.Stars.Exchange
variable {I L : Bag} {x y opt g : W} {d : Int}

def gap (x y : W) (k : Nat) :=
  initialPrice y + 25*k - (175 + finalPrice x + (if x=y then 0 else high k))

def witness (L : Bag) (x : W) (n : Nat) :=
  first x ≠ lastV x ∧ ∃ y ∈ L, first y ≠ lastV y ∧
    ∃ v : W, v <:+ x ∧ v <+: y ∧ v.length ≤ 6 ∧ n = gap x y v.length

noncomputable def extra (L : Bag) (x : W) := Classical.choose (peak (witness L x) 46)

theorem gap_bound (a : 7 < x.length) (b : 7 < y.length) {k : Nat} (l : k ≤ 6) :
    gap x y k ≤ 46 ∧ (x ≠ y → gap x y k ≤ 22) ∧
    (k ≤ 5 → x ≠ y → gap x y k ≤ 3) := by
  unfold gap initialPrice finalPrice high
  by_cases e : x=y
  · rw [ite_eq_left e]
    simp only [e,ne_eq,not_true_eq_false,false_implies,implies_true,and_true]
    omega
  rw [ite_eq_right e]
  repeat' first | omega | split

theorem expanded (r : Ready I L) : Adjusted L (extra L) := by
  intro x m i y j h v s p l
  have z := (open_exit r m).2 y j v s p l
  simp [IsOpen,i] at z
  have u : v.length ≤ 6 := by omega
  have b := (gap_bound (r.1.1 _ m) (r.1.1 _ j) u).1
  have k : gap x y v.length ≤ extra L x :=
    (Classical.choose_spec (peak (witness L x) 46)).2.2 _ b ⟨i,y,j,h,v,s,p,u,rfl⟩
  unfold gap at k
  omega

theorem exact_penalty (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Sections (L.filter looped) d) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + pay (extra L) L :=
  adjusted_bound r.1 nd c pos run (expanded r) (p.budget (closed_clean r.1 nd))

theorem cost_needed (r : Ready I L) (t : Run L [g]) (b : Beats I opt g)
    (p : Sections (L.filter looped) d) :
    103 < d + (pay (extra L) L : Int) := by
  obtain ⟨n,u,c,f,h⟩ := b
  have := exact_penalty r n c (long_opt f u c) t p
  omega

theorem sparse (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Sections (L.filter looped) 0)
    {n : Nat} (m : ∀ x ∈ L, ∀ k, witness L x k → k ≤ n) :
    103 < (L.filter (fun x => decide (0 < extra L x))).length * n := by
  have k := cost_needed r t b p
  suffices ∀ M : Bag, M ⊆ L → pay (extra L) M ≤
      (M.filter (fun x => decide (0 < extra L x))).length * n by
    have := this L (fun _ e => e)
    omega
  intro M
  induction M with
  | nil => simp [pay]
  | cons a M ih =>
    intro s
    have i := ih (fun _ j => s (mem_cons_of_mem _ j))
    have v : extra L a = 0 ∨ witness L a (extra L a) :=
      (Classical.choose_spec (peak (witness L a) 46)).2.1
    simp only [pay,map_cons,sum_cons,filter_cons,decide_eq_true_eq] at i ⊢
    split
    · rw [length_cons,Nat.succ_mul]
      rcases v with v|v
      · omega
      have := m a (s (mem_cons_self ..)) _ v
      omega
    omega

def Broader (I : Bag) := Extended I ∨ ∀ L, Ready I L →
  Cleared L ∨ ∃ d, Sections (L.filter looped) d ∧ d + (pay (extra L) L : Int) ≤ 103

theorem broader_exact : Exact8 Broader 25 12 := by
  apply Eight.sharp_class
  · intro r _
    left;left
    intro L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  rcases s with q|q
  · exact extended_exact.1 I opt g nd u q c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  have z := long_opt run u c
  rcases q L r with e|⟨d,w,n⟩
  · exact cleared_bound r nd c z t e
  have := exact_penalty r nd c z t w
  omega
end Overlap.Stars.Exchange
