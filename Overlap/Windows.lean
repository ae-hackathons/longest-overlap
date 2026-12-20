import Std
open List
namespace Overlap
abbrev W := List Nat
abbrev Bag := List W

def windows (K : Nat) (w : W) : Bag :=
  (range (w.length - K)).map fun i => (w.drop i).take (K+1)

@[simp] theorem size (K : Nat) (w : W) : (windows K w).length = w.length - K := by
  simp [windows]

variable {K : Nat} {v w x a b c : W}

theorem win_iff : x ∈ windows K w ↔ x.length = K+1 ∧ x <:+: w := by
  constructor
  · intro h
    obtain ⟨i,m,rfl⟩ := mem_map.mp h
    have l := mem_range.mp m
    exact ⟨by simp;omega, infix_iff_prefix_suffix.mpr
      ⟨_,take_prefix _ _,drop_suffix _ _⟩⟩
  · rintro ⟨l,a,b,rfl⟩
    refine mem_map.mpr ⟨a.length,mem_range.mpr (by simp;omega),?_⟩
    simp [← l]

theorem short (h : w.length ≤ K) : windows K w = [] := by
  simp [windows,Nat.sub_eq_zero_of_le h]

theorem cut (a : W) {v : W} (b : W) (h : v.length = K) :
    windows K (a ++ v ++ b) = windows K (a++v) ++ windows K (v++b) := by
  unfold windows
  simp only [length_append,h, Nat.add_sub_cancel]
  rw [show a.length + K + b.length - K = a.length + b.length by omega,
    show K + b.length - K = b.length by omega,range_add,map_append,map_map]
  congr 1
  · apply map_congr_left
    intro i hi
    rw [drop_append_of_le_length (by simp [h];have := mem_range.mp hi;omega : i ≤ (a++v).length)]
    exact take_append_of_le_length (by simp [h];have := mem_range.mp hi;omega)
  · simp [Function.comp_def,append_assoc,←drop_drop]

theorem clip (a v b : W) (h : v.length = K) :
    windows K (a ++ (v ++ b)) = windows K (a++v) ++ windows K (v++b) := by
  rw [← append_assoc,cut a b h]

theorem sublen {L R : Bag} (nd : L.Nodup) (sub : L ⊆ R) :
    L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,n⟩ := nodup_cons.mp nd
    have m := sub (mem_cons_self ..)
    have aux : xs ⊆ R.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl;contradiction
      exact (mem_erase_of_ne ne).mpr (sub (mem_cons_of_mem _ hy))
    have q := ih n aux
    rw [length_erase_of_mem m] at q
    have pos := List.length_pos_of_mem m
    simp;omega

def Covers (L : Bag) (w : W) := ∀ x ∈ L, x <:+: w

theorem min_length {L : Bag} (p : L.Perm (windows K w))
    (nd : L.Nodup) (ne : L ≠ []) : Covers L w ∧ ∀ v, Covers L v → w.length ≤ v.length := by
  have all : ∀ x ∈ L, x.length = K+1 ∧ x <:+: w :=
    fun x h => win_iff.mp (p.mem_iff.mp h)
  refine ⟨fun x h => (all x h).2,?_⟩
  intro v cv
  have s : L ⊆ windows K v := fun x m => win_iff.mpr ⟨(all x m).1,cv x m⟩
  have t := sublen nd s
  have f := p.length_eq
  rw [size] at f t
  have : 0 < L.length := length_pos_iff.mpr ne
  omega

theorem front (a : Nat) {v : W} (h : K ≤ v.length) :
    windows K (a::v) = (a::v.take K) :: windows K v := by
  have q := cut [a] (v.drop K) (show (v.take K).length = K by simp;omega)
  have t : windows K ([a]++v.take K) = [a::v.take K] := by
    unfold windows
    rw [show ([a]++v.take K).length - K = 1 by simp;omega]
    simp [List.range_succ,List.take_take]
  rw [t,append_assoc,take_append_drop] at q
  exact q
end Overlap
