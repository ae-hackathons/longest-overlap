import LengthEight.Incidence
open List
namespace Overlap.Stars.Passage
open Exchange
variable {I L : Bag} {opt g : W}

def Risk (I : Bag) :=
  Twin I ∨ BorderRisk I ∨ (ChainRisk I ∧ ∃ Q, Independent I Q ∧ 2 ≤ Q.length)

def ClearedNow (L : Bag) :=
  Certified L ∨ (∃ n, Pairs L n) ∨
  (∃ f, Partition L f ∧ Allow (Remains f L) (rawEdges (Remains f L)).length (Limit (Remains f L))) ∨
  ∃ d, Budget (L.filter looped) d ∧
    ((d ≤ 85 ∧ ¬ DoubleLink L) ∨ (∀ P, Assignment L P → d + (score (demand L) P : Int) ≤ 103) ∨
      ∃ tax offset K, Schedule L tax offset ∧ (∀ w, offset w ≤ K) ∧ K ≤ 103 ∧
        d + (pay tax L : Int) + (K : Nat) ≤ 103)

def CombinedInputs (I : Bag) := Covered I ∨ Simple I ∨ (∀ w ∈ I, Regular w) ∨
  (¬ Risk I) ∨ ∀ L, Ready I L → ClearedNow L

theorem excludes (b : Beats I opt g) (r : Ready I L) (t : Run L [g]) : ¬ ClearedNow L := by
  have ⟨nd,u,c,run,h⟩ := b
  have l := long_opt run u c
  rintro (a|⟨n,a⟩|⟨f,p,q⟩|⟨d,p,a⟩)
  · exact Nat.not_le.mpr h (certified_bound a r nd c l t)
  · have := pairs_bound a r.1 nd c t
    omega
  · exact complement b r t p q
  rcases a with ⟨e,v⟩|e|⟨tax,offset,K,v,k,m,o⟩
  · exact v (double_needed b r t p e)
  · obtain ⟨P,f,q⟩ := matching_needed b r t p
    have := e P f
    omega
  have := schedule_bound r nd c l t p v k m
  omega

theorem combined_exact : Exact8 CombinedInputs 25 12 := by
  apply Eight.sharp_class
  · intro r _
    left;left;left;left;left
    intro L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  apply Nat.le_of_not_gt
  intro h
  have b : Beats I opt g := ⟨nd,u,c,run,h⟩
  rcases s with q|⟨F,H,v,w⟩|q|q|q
  · exact Nat.not_le.mpr h (covered_exact.1 I opt g nd u q c run)
  · have := (required_tax b v).2
    omega
  · obtain ⟨w,m,n⟩ := no_regular b
    exact n (q _ m)
  · exact q (input_risk b)
  obtain ⟨L,r,t⟩ := split_any nd u run
  exact excludes b r t (q L r)

theorem joint_obstruction (b : Beats I opt g) :
    Risk I ∧ (∃ w ∈ I, ¬ Regular w) ∧
    (∀ F H, Surcharge I F H → 3*I.length + 101 < 25*(pay F I + pay H I)) ∧
    ∃ L, Ready I L ∧ Run L [g] ∧ ¬ ClearedNow L ∧
      (∀ f, Partition L f → let B := Remains f L
        133 + 13*(rawEdges B).length < 84*B.length) ∧
      ∀ d, Budget (L.filter looped) d →
        (∃ P, Assignment L P ∧ 103 < d + (score (demand L) P : Int)) ∧
        (d ≤ 85 → DoubleLink L) := by
  obtain ⟨L,r,t⟩ := split_any b.1 b.2.1 b.2.2.2.1
  exact ⟨input_risk b,no_regular b,fun _ _ v => (required_tax b v).2,
    L,r,t,excludes b r t,fun _ p => (remainder_size b r t p).1,
    fun _ p => ⟨matching_needed b r t p,double_needed b r t p⟩⟩
end Overlap.Stars.Passage
