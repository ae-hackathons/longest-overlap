import LengthEight.Rhythm
open List
namespace Overlap.Stars.Passage
open Cuts
set_option maxRecDepth 4096
variable {d e i j n k : Nat} {x y w z : W}

def ribbon (d n i : Nat) := (range n).map (fun t => (t+12-i)%d)
def read (z : W) (i : Nat) := z[i]?.getD 0

theorem model (h : Small d) (p : Cycle d x) (a : At x z i)
    (l : d ≤ z.length) (m : i ≤ 12) :
    x = (ribbon d x.length i).map (read z) := by
  apply ext_getElem (by simp [ribbon])
  intro t lt b
  have k : (t+12-i)%d < z.length := Nat.lt_of_lt_of_le
    (Nat.mod_lt _ (by unfold Small at h;omega)) l
  have f := repeat_at h p a l m lt
  rw [getElem?_eq_getElem lt,getElem?_eq_getElem k] at f
  simpa [ribbon,read,getElem?_eq_getElem k] using Option.some.inj f

def times (d : Nat) := (range d).map (fun i => i+8)
theorem times_mem (lo : 8 ≤ n) (hi : n ≤ d+7) : n ∈ times d :=
  mem_map.mpr ⟨n-8,mem_range.mpr (by omega),by omega⟩

def cross (x y : W) := (windows 7 x).any (fun a => decide (a ∈ windows 7 y))

theorem no_cross {f : Nat → Nat} (u : ¬ CommonEdge (x.map f) (y.map f)) :
    cross x y = false := by
  apply Bool.eq_false_iff.mpr
  intro c
  obtain ⟨a,i,j⟩ := any_eq_true.mp c
  apply u
  rw [CommonEdge,winMap,winMap]
  exact ⟨_,mem_map_of_mem i,mem_map_of_mem (of_decide_eq_true j)⟩

def sameTable (d : Nat) :=
  (times d).all fun n => (times d).all fun m =>
    (range d).all fun i => (range d).all fun j =>
      let x := ribbon d n i
      let y := ribbon d m j
      cross x y || decide (6 < hit x y 7 ∨ 6 < hit y x 7 ∨
        (d = 4 ∧ n = 8 ∧ m = 8 ∧ x.drop 2 = y.take 6 ∧ y.drop 2 = x.take 6))

set_option maxHeartbeats 8000000 in
theorem same_checked : [3,4].all sameTable = true := by decide +kernel

theorem rebase (h : Small d) (m : i ≤ 12) (n : Nat) :
    ribbon d n i = ribbon d n (i%d) := by
  unfold ribbon
  apply map_congr_left
  intro t _
  rcases h with rfl|rfl <;> omega

structure Opposite (x y : W) : Prop where
  lx : x.length = 8
  ly : y.length = 8
  px : Cycle 4 x
  py : Cycle 4 y
  xy : x.drop 2 = y.take 6
  yx : y.drop 2 = x.take 6

theorem same_contact (hx : 8 ≤ x.length) (hy : 8 ≤ y.length)
    (ux : x.length ≤ d+7) (uy : y.length ≤ d+7)
    (h : Small d) (p : Cycle d x) (q : Cycle d y)
    (a : At x z i) (b : At y z j) (l : 5 ≤ z.length)
    (no : ¬CommonEdge x y) (bound : Both 6 x y) : Opposite x y := by
  have u := a.1
  have v := b.1
  have m : i ≤ 12 ∧ j ≤ 12 ∧ d ≤ z.length ∧ 0 < d := by unfold Small at h;omega
  have f := model h p a m.2.2.1 m.1
  have g := model h q b m.2.2.1 m.2.1
  rw [rebase h m.1] at f
  rw [rebase h m.2.1] at g
  have k := all_eq_true.mp same_checked d (by simpa [Small] using h)
  have t := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp (all_eq_true.mp k
    _ (times_mem hx ux)) _ (times_mem hy uy)) _ (mem_range.mpr (Nat.mod_lt i m.2.2.2)))
    _ (mem_range.mpr (Nat.mod_lt j m.2.2.2))
  rw [f,g] at no bound
  simp only [no_cross no,Bool.false_or,decide_eq_true_eq] at t
  rcases t with r|r|⟨rfl,w,o,e,r⟩
  · exact False.elim (Nat.not_le.mpr r (hit_le bound.1 7))
  · exact False.elim (Nat.not_le.mpr r (hit_le bound.2 7))
  refine ⟨w,o,p,q,?_,?_⟩
  · rw [f,g,←map_drop,←map_take,e]
  rw [g,f,←map_drop,←map_take,r]

def Close (x y : W) := ∃ z : W, 6 ≤ z.length ∧ z <:+: x ∧ z <:+: y

def Sound (x : W) := 8 ≤ x.length ∧ (windows 7 x).Nodup ∧ Regular x

theorem close_opposite (s : Sound x) (t : Sound y) (a : Close x y)
    (no : ¬CommonEdge x y) (bound : Both 6 x y) : Opposite x y := by
  obtain ⟨lx,nx,d,h,p⟩ := s
  obtain ⟨ly,ny,e,u,q⟩ := t
  obtain ⟨z,l,⟨r,v,f⟩,⟨w,m,g⟩⟩ := a
  have i := at_of_eq f
  have j := at_of_eq g
  have ix := short_cycle p h nx
  have iy := short_cycle q u ny
  by_cases k : d=e
  · subst e
    exact same_contact lx ly ix iy h p q i j (by omega) no bound
  have := i.1
  have := j.1
  obtain ⟨a,b⟩ := diff_equal h u k p q i j l (by unfold Small at h;omega) (by unfold Small at u;omega)
  exact False.elim (no (same_edge (i:=0) (j:=0) lx ly
    (fun t ht => (a _ (by omega)).trans (b _ (by omega)).symm)))
end Overlap.Stars.Passage
