import LengthEight.Pattern
open List
namespace Overlap.Eight

variable {w u : W} {i n : Nat} {L : Bag}
def chunk (n : Nat) (u : W) := u.take n ++ u.take 7

theorem chunk_eq (c : ClosedAt 7 w) (l : w.length = n+7) (s : n ≤ 8) :
    w = chunk n (w.take 8) := by
  obtain ⟨z,r,p,f⟩ := c
  rw [prefix_iff_eq_take,r] at p
  rw [suffix_iff_eq_drop,r,l,Nat.add_sub_cancel] at f
  unfold chunk
  rw [take_take,Nat.min_eq_left s,take_take,show min 7 8 = 7 by decide,←p,f,take_append_drop]

theorem repeat_impossible (nd : L.Nodup) (l : 4 < L.length)
    (e : L[0]? = L[4]?) : False := by
  rw [getElem?_eq_getElem (by omega : 0 < L.length),getElem?_eq_getElem l] at e
  exact (pairwise_iff_getElem.mp nd 0 4 (by omega) l (by decide)) (Option.some.inj e)

def Ring (n : Nat) (i : Nat) (u : W) :=
  (chunk n u).take 8 = u → (windows 7 (chunk n u)).Nodup →
  vertex i <:+: chunk n u ∧ ∀ z, score z (chunk n u) =
    n * (if n = 4 then 72 + 6*z i else 42 - 3*z i)

private theorem times4 (a : Nat) : [a,a,a,a].sum = 4*a := by simp;omega
private theorem times8 (a : Nat) : [a,a,a,a,a,a,a,a].sum = 8*a := by simp;omega

set_option maxHeartbeats 3000000 in
theorem four_ring (h : u ∈ pool i) : Ring 4 i u := by
  refine unpack (P:=Ring 4 i) h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro b _
    simp [chunk,take_succ_cons,tag] at b
  · intro _ _
    refine ⟨⟨[0,0,tag i],[tag i],rfl⟩,fun z => ?_⟩
    exact times4 (72+6*z i)
  · intro _ _
    refine ⟨⟨[0,tag i],[tag i,1],rfl⟩,fun z => ?_⟩
    exact times4 (72+6*z i)
  · intro _ _
    refine ⟨⟨[tag i],[tag i,1,0],rfl⟩,fun z => ?_⟩
    exact times4 (72+6*z i)
  · intro _ _
    refine ⟨⟨[],[tag i,1,0,0],rfl⟩,fun z => ?_⟩
    exact times4 (72+6*z i)

set_option maxHeartbeats 3000000 in
theorem eight_ring (h : u ∈ pool i) : Ring 8 i u := by
  refine unpack (P:=Ring 8 i) h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _
    refine ⟨⟨[tag i,1,0,0,2],[2,1,0],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[1,0,0,2],[2,1,0,0],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[0,0,2],[2,1,0,0,tag i],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[0,2],[2,1,0,0,tag i,1],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[2],[2,1,0,0,tag i,1,0],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[],[2,1,0,0,tag i,1,0,0],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[0,0,tag i,1,0,0,2],[2],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ _
    refine ⟨⟨[0,tag i,1,0,0,2],[2,1],rfl⟩,fun z => ?_⟩
    exact times8 (42-3*z i)
  · intro _ nd
    have f : (windows 7 (chunk 8 [0,0,tag i,1,0,0,tag i,1]))[0]? =
        (windows 7 (chunk 8 [0,0,tag i,1,0,0,tag i,1]))[4]? := rfl
    exact (repeat_impossible nd (by rw [size];exact (show 4 < 8 by decide)) f).elim
  · intro _ nd
    have f : (windows 7 (chunk 8 [0,tag i,1,0,0,tag i,1,0]))[0]? =
        (windows 7 (chunk 8 [0,tag i,1,0,0,tag i,1,0]))[4]? := rfl
    exact (repeat_impossible nd (by rw [size];exact (show 4 < 8 by decide)) f).elim
  · intro _ nd
    have f : (windows 7 (chunk 8 [tag i,1,0,0,tag i,1,0,0]))[0]? =
        (windows 7 (chunk 8 [tag i,1,0,0,tag i,1,0,0]))[4]? := rfl
    exact (repeat_impossible nd (by rw [size];exact (show 4 < 8 by decide)) f).elim
  · intro _ nd
    have f : (windows 7 (chunk 8 [1,0,0,tag i,1,0,0,tag i]))[0]? =
        (windows 7 (chunk 8 [1,0,0,tag i,1,0,0,tag i]))[4]? := rfl
    exact (repeat_impossible nd (by rw [size];exact (show 4 < 8 by decide)) f).elim
end Overlap.Eight
