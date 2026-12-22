import LengthEight.Seven
open List
namespace Overlap.Stars.Exchange
open Cuts
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {h y b v : W} {a m : Nat}

def decode : W → W
  | [i,j,k,l,r] =>
    if i=j then (if j=k then [i,l] else [i,k])
    else if i=k ∧ (i=l ∨ i=r) then [i,j] else [j,i]
  | _ => []

def sample : Bag := [[0,1,0,0,0,1],[0,1,0,0],[0,0,1,0,1]]
def table5 : Bag := [[0,1,0,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,1,0,1],
  [0,1,0,1,0],[1,0,1,0,0],[0,0,1,0,0],[0,1,0,0,1],[1,0,0,1,0]]

theorem tableCheck : ∀ w ∈ sample, ∀ x ∈ cuts w, ∀ v ∈ windows 4 x, v ∈ table5 := by
  decide +kernel

theorem reads (f : Nat → Nat) (ne : f 0 ≠ f 1) (t : v ∈ table5) :
    decode (v.map f) = [f 0,f 1] := by
  simp only [table5,mem_cons,not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [decode,ne,Ne.symm ne]

def Color (w key : W) := ∀ v ∈ windows 4 w, decode v = key

theorem color (f : Nat → Nat) (ne : f 0 ≠ f 1) {u : W}
    (i : u ∈ sample) (t : h ∈ cuts (u.map f)) : Color h [f 0,f 1] := by
  rw [cutMap] at t
  obtain ⟨x,k,rfl⟩ := mem_map.mp t
  intro v m
  rw [winMap] at m
  obtain ⟨q,j,rfl⟩ := mem_map.mp m
  exact reads f ne (tableCheck _ i _ k _ j)

theorem atFive (cl : ClosedAt 7 b) (l : b.length = 12) (m : v ∈ windows 6 b) :
    b ∈ cuts (v.take 5) := by
  obtain ⟨f,rfl⟩ := spell (n:=5) cl l (by decide)
  rw [winMap] at m
  obtain ⟨u,k,rfl⟩ := mem_map.mp m
  rw [←map_take,cutMap]
  exact mem_map_of_mem ((show ∀ u ∈ windows 6 (Cuts.cut (range 5) 0),
    Cuts.cut (range 5) 0 ∈ cuts (u.take 5) by decide +kernel) u k)

theorem sixCheck :
    let w := Cuts.cut (range 6) 0
    ∀ u ∈ windows 6 w, (∀ t ∈ windows 6 w, t ∈ (windows 6 (Cuts.cut (u.take 6) 0)).take 6) ∧
        ∀ t ∈ windows 7 (Cuts.cut (u.take 6) 0), t ∈ windows 7 w := by decide +kernel

theorem six (cl : ClosedAt 7 h) (l : h.length = 13) (s : v ∈ windows 6 h) :
    (∀ t ∈ windows 6 h, t ∈ (windows 6 (Cuts.cut (v.take 6) 0)).take 6) ∧
      ∀ t ∈ windows 7 (Cuts.cut (v.take 6) 0), t ∈ windows 7 h := by
  obtain ⟨f,rfl⟩ := spell (n:=6) cl l (by decide)
  rw [winMap] at s
  obtain ⟨u,k,rfl⟩ := mem_map.mp s
  obtain ⟨a,b⟩ := sixCheck _ k
  have e : Cuts.cut (map f u |>.take 6) 0 = (Cuts.cut (u.take 6) 0).map f := by simp [Cuts.cut]
  simp only [e,winMap]
  rw [←map_take]
  constructor
  · intro w m
    obtain ⟨q,o,rfl⟩ := mem_map.mp m
    exact mem_map_of_mem (a _ o)
  intro w m
  obtain ⟨q,o,rfl⟩ := mem_map.mp m
  exact mem_map_of_mem (b _ o)

def SixGroup (h y b : W) := h.length = 13 ∧ y.length = 11 ∧ b.length = 12 ∧
  Meets h y ∧ Meets h b

def base4 : W → W
  | [a,m] => [a,m,a,a]
  | _ => []

theorem shape6 (g : SixGroup h y b) (nd : Clean 7 [h,y,b]) :
    ∃ key, (∀ w ∈ [h,y,b], Color w key) ∧ base4 key <:+: y ∧ (base4 key).length = 4 := by
  obtain ⟨l,j,t,e,f⟩ := g
  unfold Clean at nd
  rw [flatMap_cons,nodup_append,flatMap_cons,nodup_append] at nd
  have nb : ¬CommonEdge h b := by
    rintro ⟨e,i,j⟩
    exact nd.2.2 _ i _ (mem_append_right _ (mem_flatMap.mpr ⟨b,by simp,j⟩)) rfl
  obtain ⟨ch,cy,u,len,q,r⟩ := e
  obtain ⟨_,cb,v,lv,o,p⟩ := f
  have y₀ : u ∈ windows 6 y := win_iff.mpr ⟨len,r⟩
  have b₀ : v ∈ windows 6 b := win_iff.mpr ⟨lv,p⟩
  have h₀ : u ∈ windows 6 h := win_iff.mpr ⟨len,q⟩
  obtain ⟨cutY,per⟩ := small (n:=4) cy j (.inl rfl) y₀
  obtain ⟨cutH,hp⟩ := small (n:=6) ch l (.inr rfl) h₀
  obtain ⟨a,m,c,d,rfl⟩ := four len per
  have eq : c=a := Option.some.inj (congrArg (fun w => w[6]?) hp)
  subst c
  change y ∈ cuts [a,m,a,d] at cutY
  change h ∈ cuts [a,m,a,d,a,m] at cutH
  obtain ⟨g,k⟩ := six ch l h₀
  obtain ⟨v₁,v₂⟩ := neighbors (n:=5) cb t (.inr rfl) b₀
  have s := g v (win_iff.mpr ⟨lv,o⟩)
  obtain ⟨i,o⟩ := six_per cb t b₀
  change v ∈ [[a,m,a,d,a,m,a],[m,a,d,a,m,a,m],[a,d,a,m,a,m,a],
    [d,a,m,a,m,a,d],[a,m,a,m,a,d,a],[m,a,m,a,d,a,m]] at s
  have diff : m ≠ d := by
    rintro rfl
    exact bad_four cutY nd.2.1.1
  simp only [mem_cons,not_mem_nil,or_false] at s
  rcases s with rfl|rfl|rfl|rfl|rfl|rfl
  · have e : a=m := Option.some.inj i
    subst m
    exact False.elim (nb ⟨_,k [a,a,a,d,a,a,a,a] (mem_map.mpr ⟨0,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₁⟩)
  · have e : m=a := Option.some.inj i
    subst m
    exact False.elim (nb ⟨_,k [a,a,a,d,a,a,a,a] (mem_map.mpr ⟨0,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₂⟩)
  · have e : a=m := Option.some.inj i
    have t : d=a := Option.some.inj o
    exact False.elim (diff (e.symm.trans t.symm))
  · have e : d=a := Option.some.inj i
    subst d
    let f := code a m a a a
    have ne : f 0 ≠ f 1 := Ne.symm diff
    have B := atFive cb t b₀
    refine ⟨[a,m],?_,(show [a,m,a,a] <:+: _ from ⟨[],[a,m,a],rfl⟩).trans r,rfl⟩
    intro w j
    simp only [mem_cons,not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl
    · exact color f ne (u:=[0,1,0,0,0,1]) (by decide) cutH
    · exact color f ne (u:=[0,1,0,0]) (by decide) cutY
    exact color f ne (u:=[0,0,1,0,1]) (by decide) B
  · have e : a=d := Option.some.inj i
    have t : m=a := Option.some.inj o
    exact False.elim (diff (t.trans e))
  · have e : m=a := Option.some.inj i
    subst m
    exact False.elim (nb ⟨_,k [a,a,a,a,d,a,a,a] (mem_map.mpr ⟨5,mem_range.mpr (by simp [Cuts.cut]),rfl⟩),v₁⟩)
end Overlap.Stars.Exchange
