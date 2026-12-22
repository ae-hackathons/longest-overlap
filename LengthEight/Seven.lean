import LengthEight.OtherHosts
open List
namespace Overlap.Stars.Exchange
open Cuts
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {h y b u v : W} {n a m c d x z : Nat}


theorem sevenCheck :
    let w := Cuts.cut (range 7) 0
    (windows 6 w).all (fun u =>
      let r := Cuts.cut u 0
      decide ((∀ t ∈ windows 6 w, t ∈ (windows 6 r).take 7) ∧
        ∀ t ∈ windows 7 r, t ∈ windows 7 w)) = true := by decide +kernel

theorem seven (cl : ClosedAt 7 h) (l : h.length = 14) (s : u ∈ windows 6 h) :
    (∀ t ∈ windows 6 h, t ∈ (windows 6 (Cuts.cut u 0)).take 7) ∧
      ∀ t ∈ windows 7 (Cuts.cut u 0), t ∈ windows 7 h := by
  obtain ⟨f,rfl⟩ := spell (n:=7) cl l (by decide)
  rw [winMap] at s
  obtain ⟨v,k,rfl⟩ := mem_map.mp s
  obtain ⟨a,b⟩ := of_decide_eq_true (all_eq_true.mp sevenCheck v k)
  have e : Cuts.cut (map f v) 0 = (Cuts.cut v 0).map f := by simp [Cuts.cut]
  simp only [e,winMap,←map_take]
  constructor
  · intro w m
    obtain ⟨q,o,rfl⟩ := mem_map.mp m
    exact mem_map_of_mem (a _ o)
  intro w m
  obtain ⟨q,o,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (b _ o)

theorem bad_four (k : y ∈ cuts [a,m,a,m]) (nd : (windows 7 y).Nodup) : False := by
  let f := code a m a m a
  change y ∈ cuts ([0,1,0,1].map f) at k
  rw [cutMap] at k
  obtain ⟨v,p,rfl⟩ := mem_map.mp k
  rw [winMap] at nd
  have g : (windows 7 v).Nodup :=
    Pairwise.of_map _ (fun _ _ t eq => t (congrArg _ eq)) nd
  exact (show ∀ v ∈ cuts [0,1,0,1], ¬(windows 7 v).Nodup by decide +kernel) v p g

theorem seven_impossible (l : h.length = 14) (j : y.length = 11) (t : b.length = 12)
    (e : Meets h y) (f : Meets h b) (nd : Clean 7 [h,y,b]) : False := by
  unfold Clean at nd
  rw [flatMap_cons,nodup_append,flatMap_cons,nodup_append] at nd
  have nb : ¬CommonEdge h b := by
    rintro ⟨e,i,j⟩
    exact nd.2.2 _ i _ (mem_append_right _ (mem_flatMap.mpr ⟨b,by simp,j⟩)) rfl
  obtain ⟨ch,cy,u,len,q,r⟩ := e
  obtain ⟨_,cb,v,lv,o,p⟩ := f
  have y₀ : u ∈ windows 6 y := win_iff.mpr ⟨len,r⟩
  have b₀ : v ∈ windows 6 b := win_iff.mpr ⟨lv,p⟩
  obtain ⟨cutY,per⟩ := small (n:=4) cy j (.inl rfl) y₀
  obtain ⟨a,m,c,d,rfl⟩ := four len per
  change y ∈ cuts [a,m,c,d] at cutY
  obtain ⟨g,k⟩ := seven ch l (win_iff.mpr ⟨len,q⟩)
  obtain ⟨v₁,v₂⟩ := neighbors (n:=5) cb t (.inr rfl) b₀
  have s := g v (win_iff.mpr ⟨lv,o⟩)
  obtain ⟨i,o⟩ := six_per cb t b₀
  change v ∈ [[a,m,c,d,a,m,c],[m,c,d,a,m,c,a],[c,d,a,m,c,a,m],[d,a,m,c,a,m,c],
    [a,m,c,a,m,c,d],[m,c,a,m,c,d,a],[c,a,m,c,d,a,m]] at s
  simp only [mem_cons,not_mem_nil,or_false] at s
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e : a=m := Option.some.inj i
    have t : m=c := Option.some.inj o
    subst a c
    exact nb ⟨_,k [m,m,m,d,m,m,m,m] (mem_map.mpr ⟨0,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₁⟩
  · have e : m=c := Option.some.inj i
    have t : c=a := Option.some.inj o
    subst m a
    exact nb ⟨_,k [c,c,c,d,c,c,c,c] (mem_map.mpr ⟨0,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₂⟩
  · have e : c=a := Option.some.inj i
    have t : d=m := Option.some.inj o
    subst c d
    exact bad_four cutY nd.2.1.1
  · have e : d=m := Option.some.inj i
    have t : a=c := Option.some.inj o
    subst c d
    exact bad_four cutY nd.2.1.1
  · have e : a=c := Option.some.inj i
    have t : m=d := Option.some.inj o
    subst c d
    exact bad_four cutY nd.2.1.1
  · have e : m=d := Option.some.inj i
    have t : c=a := Option.some.inj o
    subst c d
    exact bad_four cutY nd.2.1.1
  · have e : c=a := Option.some.inj i
    have t : a=m := Option.some.inj o
    subst c m
    exact nb ⟨_,k [a,a,a,a,d,a,a,a] (mem_map.mpr ⟨6,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₁⟩
end Overlap.Stars.Exchange
