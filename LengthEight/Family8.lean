import LengthEight.Allocation
open List
namespace Overlap.Eight

def input (r : Nat) := windows 7 (Master 0 0 (range r))

theorem closed_master (ids : List Nat) : ClosedAt 7 (Master 0 0 ids) := by
  refine ⟨H 0 0,rfl,prefix_append ..,?_⟩
  obtain ⟨js,h⟩ : ∃ js : List Nat, ids = js.reverse := ⟨_, (reverse_reverse ids).symm⟩
  rw [h]
  cases js with
  | nil => exact ⟨[],by simp [Master]⟩
  | cons i ids =>
    exact ⟨Master 0 0 ids.reverse ++ Q 0 0 i ++ [tag i],by simp [Master,Good,P]⟩

theorem by_blocks (ids : List Nat) :
    (windows 7 (Master 0 0 ids)).Perm (ids.flatMap pool) := by
  have eq : ids.flatMap pool = (Live 0 0 ids).flatMap (windows 7) := by
    unfold Live
    induction ids with
    | nil => rfl
    | cons i T ih =>
      rw [flatMap_cons,split_pool,flatMap_cons,flatMap_append,ih]
  rw [eq]
  exact master_perm (d:=0) (t:=0) ids

theorem pool_total (z : Nat → Nat) (h : ∀ j, z j ≤ 2) (i : Nat) :
    bill z (pool i) = 624 := by
  change ([42-3*z i,42-3*z i,42-3*z i,42-3*z i,42-3*z i,42-3*z i,42-3*z i,42-3*z i,72+6*z i,72+6*z i,72+6*z i,72+6*z i] : List Nat).sum = 624
  have := h i
  simp;omega

theorem block_bill (z : Nat → Nat) (h : ∀ j, z j ≤ 2) (ids : List Nat) :
    bill z (ids.flatMap pool) = 52*(ids.flatMap pool).length := by
  induction ids with
  | nil => rfl
  | cons i T ih =>
    have v := pool_total z h i
    have q : (pool i).length = 12 := rfl
    rw [flatMap_cons,length_append,q]
    unfold bill at *
    rw [map_append,sum_append,v,ih];omega

theorem family_clean (r : Nat) : (input r).Nodup :=
  (master_perm (d:=0) (t:=0) (range r)).nodup_iff.mpr (clean_live nodup_range)

theorem family_size (r : Nat) : (input r).length = r*12 := by
  unfold input Master
  rw [size,length_append,lenH,uniform_sum _ (lenGood 0 0),length_range]
  change 7+r*12-7 = _
  omega

/-- This upper bound quantifies over every greedy run from the raw inputs. -/
theorem family_upper {r : Nat} {w : W} (h : Run (input r) [w]) :
    w.length ≤ r*25 := by
  have q : (input r).Perm ((range r).flatMap pool) := by_blocks _
  have a : ∀ x ∈ input r, Allowed x := by
    intro x m
    obtain ⟨i,_,g⟩ := mem_flatMap.mp (q.mem_iff.mp m)
    exact ⟨i,g⟩
  have b : ∀ z, (∀ j, z j ≤ 2) → bill z (input r) ≤ 52*(input r).length := by
    intro z f
    rw [bill_perm z q,q.length_eq,block_bill z f];exact Nat.le_refl _
  have c := unrestricted_order (family_clean r) (fun _ m => (win_iff.mp m).1)
    (closed_windows (closed_master _)) a b h
  rw [family_size] at c
  omega

/-- The optimum and worst legal length, on exactly the same input. -/
theorem family_exact (r : Nat) (hr : 0 < r) :
    (input r).Nodup ∧ (input r).length = r*12 ∧ (∀ x ∈ input r, x.length = 8) ∧
    (∃ best, Covers (input r) best ∧ best.length = r*12+7 ∧
      (∀ v, Covers (input r) v → best.length ≤ v.length) ∧ Run (input r) [best]) ∧
    (∃ worst, Run (input r) [worst] ∧ worst.length = r*25 ∧
      (∀ w, Run (input r) [w] → w.length ≤ worst.length)) := by
  let ids := range r
  have c := clean_live (d:=0) (t:=0) (ids:=ids) nodup_range
  have a := family_clean r
  have n := family_size r
  have ne : input r ≠ [] := length_pos_iff.mp (by omega)
  obtain ⟨cv,lb⟩ := min_length (Perm.refl _) a ne
  have b : (Master 0 0 ids).length = r*12+7 := by
    rw [Master,length_append,lenH,uniform_sum ids (lenGood 0 0),length_range,Nat.add_comm]
    rfl
  refine ⟨a,n,fun _ m => (win_iff.mp m).1,⟨_,cv,b,lb,?_⟩,
    ⟨(ids.map (Bad 0 0)).flatten,?_,?_,?_⟩⟩
  · have f := phase_all (R:=[Master 0 0 ids]) (K:=7) (L:=[])
    simp only [append_nil,mem_singleton,forall_eq,flatMap_cons,flatMap_nil] at f
    exact f (by omega) (by simpa [Clean,ids,input] using a)
  · have long : ∀ w ∈ Live 0 0 ids, 7 < w.length := by
      intro w m
      obtain ⟨i,_,mw⟩ := mem_flatMap.mp m
      simp [Pieces] at mw
      rcases mw with rfl|rfl <;> simp [K]
    have g := play (d:=0) (t:=0) (ids:=ids) (prev:=[]) (by simpa [ids] using nodup_range (n:=r))
    simp only [append_nil,map_nil] at g
    have z := finish (sep_bad (d:=0) (t:=0) (ids:=ids) nodup_range) (by simp [ids];omega)
    exact reassemble a ⟨long,master_perm (d:=0) (t:=0) ids⟩ (.trans g z)
  · rw [uniform_sum ids (lenBad 0 0),length_range];rfl
  · rw [uniform_sum ids (lenBad 0 0),length_range]
    exact fun _ g => family_upper g

theorem fifteen {w : W} (h : Run (input 15) [w]) : w.length ≤ 375 := family_upper h
end Overlap.Eight
