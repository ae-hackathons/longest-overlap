import LengthEight.LocalCuts
open List
namespace Overlap.Stars.Cuts
set_option maxRecDepth 4096
variable {x y u : W} {n : Nat}

theorem winMap (f : Nat → Nat) (x : W) (n : Nat) :
    windows n (x.map f) = (windows n x).map (map f) := by
  simp [windows,Function.comp_def]

theorem cutMap (f : Nat → Nat) (x : W) :
    cuts (x.map f) = (cuts x).map (map f) := by
  simp [cuts,cut,Function.comp_def]

theorem mapped (h : x.length = n) : ∃ f : Nat → Nat, x = (range n).map f := by
  refine ⟨fun i => x[i]?.getD 0,?_⟩
  apply ext_getElem (by simp [h])
  intro i a b
  simp [getElem?_eq_getElem a]

theorem spell (c : ClosedAt 7 x) (l : x.length = n+7) (d : 4 ≤ n) :
    ∃ f : Nat → Nat, x = (cut (range n) 0).map f := by
  obtain ⟨u,g,r,s⟩ := c
  rw [prefix_iff_eq_take,g] at r
  rw [suffix_iff_eq_drop,g,l,Nat.add_sub_cancel] at s
  let a := x.take n
  have la : a.length = n := by simp [a,l]
  have e : x = a ++ x.take 7 := by rw [←r,s];exact (take_append_drop ..).symm
  have k : x.take 7 = (a ++ a ++ a).take 7 := by
    have b := congrArg (take 7) e
    conv => lhs;rw [b]
    rw [take_append, take_take (i:=7-a.length) (j:=7), Nat.min_eq_left (by omega : 7-a.length ≤ 7)]
    have t := congrArg (take (7-a.length)) e
    rw [t,take_append,take_take (i:=7-a.length-a.length) (j:=7),Nat.min_eq_left (by omega : 7-a.length-a.length ≤ 7)]
    simp [append_assoc,take_append,show 7-a.length-a.length=0 by omega]
  obtain ⟨f,m⟩ := mapped la
  refine ⟨f,?_⟩
  simp only [cut,drop_zero,length_range,map_take,map_append,←m,append_assoc]
  rw [take_append,take_of_length_le (by omega : a.length ≤ n + 7),la,show n+7-n=7 by omega]
  rw [append_assoc] at k
  rw [←k]
  exact e

def base (n : Nat) (u : W) := (u.take n)
def vertex (a : W) := (cut a 0).take 7

theorem smallCheck : [4,6].all (fun n =>
    let x := cut (range n) 0
    (windows 6 x).all fun v => decide (x ∈ cuts (base n v) ∧ v = vertex (base n v))) = true := by
  decide +kernel

theorem small (c : ClosedAt 7 x) (l : x.length = n+7) (d : n=4 ∨ n=6)
    (m : u ∈ windows 6 x) : x ∈ cuts (u.take n) ∧ u = vertex (u.take n) := by
  obtain ⟨f,rfl⟩ := spell c l (by omega)
  rw [winMap] at m
  obtain ⟨v,k,rfl⟩ := mem_map.mp m
  obtain ⟨a,b⟩ := of_decide_eq_true (all_eq_true.mp
    (all_eq_true.mp smallCheck n (by simpa using d)) v k)
  refine ⟨?_,?_⟩
  · rw [←map_take,cutMap]
    exact mem_map_of_mem a
  rw [←map_take]
  simpa only [vertex,cut,base,map_take,map_drop,map_append,length_take,length_append,length_cons,length_nil,length_map] using congrArg (map f) b

theorem bigCheck :
    let x := cut (range 8) 0
    (windows 6 x).all (fun v => (range 8).any fun t =>
      decide (x ∈ cuts (v++[t]) ∧ ∀ w ∈ windows 6 x, w ∈ windows 6 (cut (v++[t]) 0))) = true := by
  decide +kernel

theorem big (c : ClosedAt 7 x) (l : x.length = 15)
    (m : u ∈ windows 6 x) : ∃ t, x ∈ cuts (u++[t]) ∧
      ∀ w ∈ windows 6 x, w ∈ windows 6 (cut (u++[t]) 0) := by
  obtain ⟨f,rfl⟩ := spell (n:=8) c l (by decide)
  rw [winMap] at m
  obtain ⟨v,k,rfl⟩ := mem_map.mp m
  obtain ⟨t,_,h⟩ := any_eq_true.mp (all_eq_true.mp bigCheck v k)
  obtain ⟨a,b⟩ := of_decide_eq_true h
  refine ⟨f t,?_,?_⟩
  · simpa only [←cutMap,map_append,map_cons,map_nil] using
      (show map f _ ∈ (cuts (v ++ [t])).map (map f) from mem_map_of_mem a)
  rw [winMap]
  intro w z
  obtain ⟨q,j,rfl⟩ := mem_map.mp z
  have r := mem_map_of_mem (f:=map f) (b q j)
  rw [←winMap] at r
  simpa only [cut,map_take,map_drop,map_append,map_cons,map_nil,length_take,length_append,length_cons,length_nil,length_map] using r
end Overlap.Stars.Cuts
