import LengthEight.Cuts
open List
namespace Overlap.Stars.Cuts
variable {h a b : Account} {u v w : W} {f : Nat → Nat}

theorem transfer (t : Nat × Nat × Nat × Nat)
    (c : check u v w (hit u v 7) (hit v u 7) t = true)
    (p : Safe ⟨u.map f,t.1,t.2.1⟩ ⟨v.map f,t.2.2.1,t.2.2.2⟩)
    (q : Safe ⟨u.map f,t.1,t.2.1⟩ ⟨w.map f,0,0⟩)
    (r : Safe ⟨v.map f,t.2.2.1,t.2.2.2⟩ ⟨w.map f,0,0⟩) :
    let T : List Account := [⟨u.map f,t.1,t.2.1⟩,⟨v.map f,t.2.2.1,t.2.2.2⟩,⟨w.map f,0,0⟩]
    0 < total (exposedL [f 1]) T ∧ 0 < total (exposedR [f 1]) T := by
  have i := hit_le q.1 7
  have j := hit_le q.2 7
  have k := hit_le r.1 7
  have l := hit_le r.2 7
  simp [cap] at i j k l
  unfold check at c
  have z := of_decide_eq_true c ⟨hit_le p.1 7,hit_le p.2 7,i,j,k,l⟩
  have ml {y : W} (a : [1] <+: y) : [f 1] <+: y.map f := a.map f
  have mr {y : W} (a : [1] <:+ y) : [f 1] <:+ y.map f := a.map f
  have aux (p : Prop) [Decidable p] : 0 < (if p then 1 else 0 : Nat) ↔ p := by split <;> simp_all only [Nat.lt_add_one,iff_self] <;> simp_all
  simp [total,exposedL,exposedR,Nat.add_pos_iff_pos_or_pos,aux] at z ⊢
  obtain ⟨z₁,z₂⟩ := z
  constructor
  · rcases z₁ with ⟨d,e⟩|⟨d,e⟩|e
    · exact .inl ⟨d,ml e⟩
    · exact .inr (.inl ⟨d,ml e⟩)
    · exact .inr (.inr (ml e))
  · rcases z₂ with ⟨d,e⟩|⟨d,e⟩|e
    · exact .inl ⟨d,mr e⟩
    · exact .inr (.inl ⟨d,mr e⟩)
    · exact .inr (.inr (mr e))

def Pattern (m : Nat) (x y z : W) := ∃ (row : W × W × W) (f : Nat → Nat),
  row ∈ rows ∧ f 1 = m ∧ ∃ u ∈ cuts row.1, ∃ v ∈ cuts row.2.1, ∃ w ∈ cuts row.2.2,
    x = u.map f ∧ y = v.map f ∧ z = w.map f

theorem detected {m : Nat} (pat : Pattern m h.word a.word b.word)
    (p : Safe h a) (q : Safe h b) (r : Safe a b)
    (len : h.cost+a.cost = 2) (free : b.cost = 0) :
    0 < total (exposedL [m]) [h,a,b] ∧ 0 < total (exposedR [m]) [h,a,b] := by
  obtain ⟨x,l,i⟩ := h
  obtain ⟨y,j,k⟩ := a
  obtain ⟨z,s,t⟩ := b
  simp only [Account.cost] at len free
  obtain ⟨rfl,rfl⟩ : s = 0 ∧ t = 0 := by omega
  obtain ⟨row,f,e,rfl,u,d,v,g,w,h,ex,ey,ez⟩ := pat
  change x = _ at ex
  change y = _ at ey
  change z = _ at ez
  subst x y z
  have o := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp checked row e) u d) v g
  rcases Bool.or_eq_true_iff.mp o with bad|ok
  · have := of_decide_eq_true bad
    have i₁ := hit_le p.1 7
    have i₂ := hit_le p.2 7
    have u := caps (⟨u.map f,l,i⟩) (⟨v.map f,j,k⟩)
    simp only [Account.cost] at u
    omega
  exact transfer (l,i,j,k)
    (all_eq_true.mp (all_eq_true.mp ok w h) _ (bills_complete (by omega))) p q r
end Overlap.Stars.Cuts
