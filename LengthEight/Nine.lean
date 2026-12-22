import LengthEight.OpenBound
open List
namespace Overlap.Stars.Exchange
open Cuts
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {h y b u v : W} {n a m c d x z : Nat}

theorem nineCheck :
    let w := Cuts.cut (range 9) 0
    (windows 6 w).all (fun u => (range 9).any fun x => (range 9).any fun z =>
      let r := Cuts.cut (u++[x,z]) 0
      decide ((∀ t ∈ windows 6 w, t ∈ (windows 6 r).take 9) ∧
        ∀ t ∈ windows 7 r, t ∈ windows 7 w)) = true := by decide +kernel

theorem nine (cl : ClosedAt 7 h) (l : h.length = 16) (s : u ∈ windows 6 h) :
    ∃ x z : Nat, (∀ t ∈ windows 6 h, t ∈ (windows 6 (Cuts.cut (u++[x,z]) 0)).take 9) ∧
      ∀ t ∈ windows 7 (Cuts.cut (u++[x,z]) 0), t ∈ windows 7 h := by
  obtain ⟨f,rfl⟩ := spell (n:=9) cl l (by decide)
  rw [winMap] at s
  obtain ⟨v,k,rfl⟩ := mem_map.mp s
  obtain ⟨x,_,i⟩ := any_eq_true.mp (all_eq_true.mp nineCheck v k)
  obtain ⟨z,_,j⟩ := any_eq_true.mp i
  obtain ⟨a,b⟩ := of_decide_eq_true j
  have e : Cuts.cut (map f v ++ [f x,f z]) 0 = (Cuts.cut (v++[x,z]) 0).map f := by
    simp [Cuts.cut]
  refine ⟨f x,f z,?_⟩
  simp only [e,winMap,←map_take]
  constructor
  · intro w m
    obtain ⟨q,o,rfl⟩ := mem_map.mp m
    exact mem_map_of_mem (a _ o)
  intro w m
  obtain ⟨q,o,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (b _ o)

theorem nine_near (l : h.length = 16) (j : y.length = 11) (t : b.length = 12)
    (e : Meets h y) (f : Meets h b) (no : ¬CommonEdge h y) (nb : ¬CommonEdge h b) :
    Forces 5 y b := by
  obtain ⟨ch,cy,u,len,q,r⟩ := e
  obtain ⟨_,cb,v,lv,o,p⟩ := f
  have y₀ : u ∈ windows 6 y := win_iff.mpr ⟨len,r⟩
  have b₀ : v ∈ windows 6 b := win_iff.mpr ⟨lv,p⟩
  obtain ⟨_,per⟩ := small (n:=4) cy j (.inl rfl) y₀
  obtain ⟨a,m,c,d,rfl⟩ := four len per
  obtain ⟨x,z,g,k⟩ := nine ch l (win_iff.mpr ⟨len,q⟩)
  obtain ⟨u₁,u₂⟩ := neighbors (n:=4) cy j (.inl rfl) y₀
  obtain ⟨v₁,v₂⟩ := neighbors (n:=5) cb t (.inr rfl) b₀
  have s := g v (win_iff.mpr ⟨lv,o⟩)
  have near' {w : W} (m : w <:+: [a,m,c,d,a,m,c]) (n : w <:+: v) (len : w.length = 6) :
      Forces 5 y b := six_common (p:=4) (q:=5) cy cb j t (by decide) (by decide)
        (win_iff.mpr ⟨len,m.trans r⟩) (win_iff.mpr ⟨len,n.trans p⟩) (by decide)
  have left : d ≠ z := by
    rintro rfl
    exact no ⟨_,k [d,a,m,c,d,a,m,c] (mem_map.mpr ⟨8,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),u₂⟩
  have right : d ≠ x := by
    rintro rfl
    exact no ⟨_,k [a,m,c,d,a,m,c,d] (mem_map.mpr ⟨0,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),u₁⟩
  obtain ⟨i,o⟩ := six_per cb t b₀
  change v ∈ [[a,m,c,d,a,m,c],[m,c,d,a,m,c,x],[c,d,a,m,c,x,z],[d,a,m,c,x,z,a],
    [a,m,c,x,z,a,m],[m,c,x,z,a,m,c],[c,x,z,a,m,c,d],[x,z,a,m,c,d,a],[z,a,m,c,d,a,m]] at s
  simp only [mem_cons,not_mem_nil,or_false] at s
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact near' (w:=[a,m,c,d,a,m]) ⟨[],[c],rfl⟩ ⟨[],[c],rfl⟩ rfl
  · exact near' (w:=[m,c,d,a,m,c]) ⟨[a],[],rfl⟩ ⟨[],[x],rfl⟩ rfl
  · exact False.elim (left (Option.some.inj o))
  · exact False.elim (left (Option.some.inj i))
  · exact False.elim (nb ⟨_,k [a,m,c,x,z,a,m,c] (mem_map.mpr ⟨4,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₁⟩)
  · exact False.elim (nb ⟨_,k [a,m,c,x,z,a,m,c] (mem_map.mpr ⟨4,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₂⟩)
  · exact False.elim (right (Option.some.inj o.symm))
  · exact False.elim (right (Option.some.inj i.symm))
  · exact near' (w:=[a,m,c,d,a,m]) ⟨[],[c],rfl⟩ ⟨[z],[],rfl⟩ rfl
end Overlap.Stars.Exchange
