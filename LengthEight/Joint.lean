import LengthEight.Restrictions
open List
namespace Overlap.Stars.Passage
open Cuts
set_option maxRecDepth 4096
variable {x y z : W} {i j d : Nat}

def Joint (x y : W) := 8 ≤ x.length ∧ x.length ≤ 11 ∧ y.length = 12 ∧
  Cycle 4 x ∧ Cycle 5 y ∧ ∃ z : W, z.length = 7 ∧ z <:+: x ∧ z <:+: y

def band (d n i : Nat) := (range n).map (fun t => if (t+20-i)%d=3 then 3 else 0)

theorem band_model (h : d = 4 ∨ d = 5) (p : Cycle d x) (a : At x z i)
    (m : i ≤ 20) (l : z.length = 7) (q : Cycle 4 z) (r : Cycle 5 z) :
    x = (band d x.length i).map (read z) := by
  have e := q 4 0 (by omega) (by omega) rfl
  have f := (q 1 5 (by omega) (by omega) rfl).trans (r 5 0 (by omega) (by omega) rfl)
  have g := (q 2 6 (by omega) (by omega) rfl).trans ((r 6 1 (by omega) (by omega) rfl).trans f)
  apply ext_getElem (by simp [band])
  intro t lt b
  let k := (t+20-i)%d
  have u : k < d := Nat.mod_lt _ (by omega)
  have v : k < z.length := by omega
  have := a.1
  have w : x[t]? = z[k]? := by
    rw [←a.2 _ v]
    apply p _ _ lt (by omega)
    unfold k
    rcases h with rfl|rfl <;> omega
  rw [getElem?_eq_getElem lt] at w
  simp only [band,getElem_map,getElem_range,read]
  change x[t] = (z[if k=3 then 3 else 0]?).getD 0
  have o : z[k]? = z[if k=3 then 3 else 0]? := by
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with c|c|c|c|c <;> simp [c,e,f,g]
  rw [←o,←w];rfl

def decode : W → W
  | [a,b,c,d,e] => if a=b ∨ a=c then
      [a, if a≠b then b else if a≠c then c else if a≠d then d else e] else [b,a]
  | _ => []

def forms : Bag := [[3,0,0,0,0],[0,3,0,0,0],[0,0,3,0,0],[0,0,0,3,0],[0,0,0,0,3],[3,0,0,0,3]]
def Color (x k : W) := ∀ v ∈ windows 4 x, decode v = k
def mark : W → W
  | [a,b] => [a,a,a,b,a,a,a,a]
  | _ => []

theorem paint (f : Nat → Nat) (t : ∀ v ∈ windows 4 x, v ∈ forms) :
    Color (x.map f) [f 0,f 3] := by
  intro v m
  rw [winMap] at m
  obtain ⟨q,j,rfl⟩ := mem_map.mp m
  have a := t _ j
  simp only [forms,mem_cons,not_mem_nil,or_false] at a
  by_cases ne : f 0 = f 3
  · rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [decode,ne]
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [decode,ne,Ne.symm ne]

set_option maxHeartbeats 8000000 in
theorem joint_checked :
    ∀ n ∈ times 4, ∀ i ∈ range (n-6), ∀ j ∈ range 6,
      let a := band 4 n i
      let b := band 5 12 j
      (∀ v ∈ windows 4 a, v ∈ forms) ∧ (∀ v ∈ windows 4 b, v ∈ forms) ∧
      [0,0,0,3,0,0,0,0] ∈ windows 7 b ∧
      350 ≤ 13*(n+12) + 6*(hit a b 7 + hit b a 7) + 59 := by decide +kernel

theorem shape (h : Joint x y) :
    (∃ k, (∀ w ∈ [x,y], Color w k) ∧ mark k ∈ windows 7 y) ∧
    ∀ a b : Account, a.word = x → b.word = y → Safe a b → Paid [a,b] 59 := by
  obtain ⟨l,o,r,p,q,z,s,⟨u,v,c⟩,⟨w,t,g⟩⟩ := h
  have i := at_of_eq c
  have j := at_of_eq g
  have := i.1
  have := j.1
  have a1 := band_model (.inl rfl) p i (by omega) s (periodic p i) (periodic q j)
  have b1 := band_model (.inr rfl) q j (by omega) s (periodic p i) (periodic q j)
  rw [r] at b1
  obtain ⟨e,d,k,m⟩ := joint_checked _ (times_mem l o) _ (mem_range.mpr (by omega : u.length < x.length-6))
    _ (mem_range.mpr (by omega : w.length < 6))
  constructor
  · refine ⟨[read z 0,read z 3],?_,?_⟩
    · intro a h
      simp only [mem_cons,not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · rw [a1]; exact paint _ e
      rw [b1];exact paint _ d
    rw [b1,winMap]
    exact mem_map.mpr ⟨_,k,rfl⟩
  intro a b h f z
  obtain ⟨p1,p2⟩ := z
  rw [h,f,a1,b1] at p1 p2
  have := hit_le p1 7
  have := hit_le p2 7
  have := caps a b
  simp [Paid,letters,total,h,f,r]
  omega
end Overlap.Stars.Passage
