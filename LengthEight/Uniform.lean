import LengthEight.Separated
open List
namespace Overlap.Stars
variable {h x y : W} {L I : Bag} {p q n k : Nat}

/-- Packing on the cyclic list of host sites. -/
def Distances (f : W → Nat) (p n : Nat) (x y : W) :=
  f x + n ≤ f y ∧ f y + n ≤ p + f x

theorem line_pack {f : W → Nat} (a : (x::L).Pairwise (Distances f p n)) :
    ∃ z ∈ x::L, f x + n*L.length ≤ f z := by
  induction L generalizing x with
  | nil => exact ⟨x,mem_cons_self ..,by simp⟩
  | cons y L ih =>
    obtain ⟨u,v⟩ := pairwise_cons.mp a
    obtain ⟨z,m,b⟩ := ih v
    have := (u y (mem_cons_self ..)).1
    exact ⟨z,mem_cons_of_mem _ m,by rw [length_cons,Nat.mul_succ];omega⟩

theorem ring_pack {f : W → Nat} (a : L.Pairwise (Distances f p n)) (l : n ≤ p) :
    n*L.length ≤ p := by
  match L with
  | [] => simp
  | [_] => simpa
  | x::y::L =>
    obtain ⟨u,v⟩ := pairwise_cons.mp a
    obtain ⟨z,m,b⟩ := line_pack v
    have := (u y (mem_cons_self ..)).1
    have := (u z m).2
    rw [length_cons,length_cons,Nat.mul_succ,Nat.mul_succ];omega

def Uniform (h : W) (L : Bag) (q : Nat) :=
  14 ≤ h.length ∧ ClosedAt 7 h ∧ 1 ≤ q ∧ q ≤ 6 ∧
  ∀ x ∈ L, x.length = q+7 ∧ Meets x h

theorem occupancy (a : Uniform h L q) (nd : Clean 7 L) :
    (8-q)*L.length ≤ h.length-7 := by
  obtain ⟨l,c,r,t,v⟩ := a
  let f := place h
  let le := fun x y => decide (f x ≤ f y)
  let S := L.mergeSort le
  have e : S.Perm L := mergeSort_perm ..
  rw [←e.length_eq]
  apply ring_pack (f:=f) _ (by omega)
  have u : S.Pairwise (fun x y => le x y = true) :=
    pairwise_mergeSort (by simp [le];intros;omega) (by simp [le];intros;omega) _
  have b : S.Pairwise (fun x y => ∀ w ∈ windows 7 x, w ∉ windows 7 y) := by
    have w := (e.flatMap_right (windows 7)).nodup_iff.mpr nd
    clear u e v nd
    generalize S = T at w ⊢
    induction T with
    | nil => simp
    | cons y T ih =>
      rw [flatMap_cons,nodup_append] at w
      refine pairwise_cons.mpr ⟨?_,ih w.2.1⟩
      intro z m a i j
      exact w.2.2 a i a (mem_flatMap.mpr ⟨z,m,j⟩) rfl
  apply Pairwise.imp_of_mem _ (show S.Pairwise (fun x y =>
      le x y = true ∧ ∀ w ∈ windows 7 x, w ∉ windows 7 y) from by
    apply pairwise_iff_forall_sublist.mpr
    exact fun m => ⟨pairwise_iff_forall_sublist.mp u m,pairwise_iff_forall_sublist.mp b m⟩)
  intro x y i j z
  obtain ⟨lx,mx⟩ := v x (e.mem_iff.mp i)
  obtain ⟨ly,my⟩ := v y (e.mem_iff.mp j)
  have ord : f x ≤ f y := of_decide_eq_true z.1
  obtain ⟨sx,ix⟩ := position mx (by omega)
  obtain ⟨sy,iy⟩ := position my (by omega)
  have d : Spot h y (f x + (f y - f x)) := by rw [Nat.add_sub_cancel' ord];exact sy
  have h₁ := spaced mx.1 my.1 lx ly r sx d z.2
  have len : h.length=h.length-7+7 := by omega
  have m := moved c len sy 0
  simp [slide] at m
  have last := moved c len sx (h.length-7)
  unfold Distances f at *
  rw [slide,ite_eq_left_iff.mpr (fun e => (e (by omega)).elim),
    show h.length-7+place h x=place h y+(h.length-7+place h x-place h y) by omega] at last
  have h₂ := spaced my.1 mx.1 ly lx r m last (fun w j i => z.2 w i j)
  omega

theorem uniform_size (a : Uniform h L q) (nd : Clean 7 (h::L)) :
    8*L.length ≤ ((h::L).flatMap (windows 7)).length := by
  unfold Clean at nd
  rw [flatMap_cons,nodup_append] at nd
  have z := occupancy a nd.2.1
  have u := a.2.2.2.2
  have v : (L.flatMap (windows 7)).length=q*L.length := by
    clear z a nd
    induction L with
    | nil => simp
    | cons x L ih =>
      simp only [flatMap_cons,length_append,size,length_cons,Nat.mul_succ,
        (u x (mem_cons_self ..)).1,ih (fun _ m => u _ (mem_cons_of_mem _ m))]
      omega
  rw [flatMap_cons,length_append,size,v]
  have : 8*L.length = (8-q)*L.length + q*L.length := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (show q ≤ 8 by have := a.2.2.2.1;omega)]
  omega

/-- Count the hosts and the attached cycles separately, allowing arbitrary
    reordering and a different period for each host. -/
inductive Blocks : Bag → Nat → Nat → Prop where
  | group {h : W} {L : Bag} {q : Nat} (a : Uniform h L q) : Blocks (h::L) 1 L.length
  | append {L M : Bag} {k n j m : Nat} (a : Blocks L k n) (b : Blocks M j m) :
      Blocks (L++M) (k+j) (n+m)
  | perm {L M : Bag} {k n : Nat} (e : L.Perm M) (a : Blocks L k n) : Blocks M k n

theorem packed (a : Blocks L k n) (nd : Clean 7 L) :
    L.length = k+n ∧ 8*n ≤ (L.flatMap (windows 7)).length := by
  induction a with
  | group a => exact ⟨by simp [Nat.add_comm],uniform_size a nd⟩
  | append a b i j =>
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨_,_⟩ := i nd.1
    obtain ⟨_,_⟩ := j nd.2.1
    rw [flatMap_append,length_append,length_append];omega
  | perm e a i =>
    have t := e.flatMap_right (windows 7)
    rw [←e.length_eq,←t.length_eq]
    exact i (t.nodup_iff.mpr nd)

theorem many_hosts {g opt : W} (a : Blocks L k n) (nd : I.Nodup)
    (d : Decomp I L) (c : Covers I opt) (run : Run L [g]) :
    12*g.length + 175 + 20*n + 13*(I.length - 8*n) ≤ 25*opt.length + 84*k := by
  obtain ⟨v,b⟩ := packed a (d.2.nodup_iff.mp nd)
  rw [←d.2.length_eq] at b
  have u : ∀ x ∈ I, x.length = 8 := by
    intro x m
    obtain ⟨_,_,j⟩ := mem_flatMap.mp (d.2.mem_iff.mp m)
    exact (win_iff.mp j).1
  have l := long_opt (reassemble nd d run) u c
  have z := shortfall d nd c
  have q := window_sum (L:=L) (fun _ m => Nat.le_of_lt (d.1 _ m))
  rw [←d.2.length_eq] at q
  obtain ⟨T,e,_,y⟩ := ledger run
  have := letters_eq e
  unfold letters at this
  omega

theorem dense {g opt : W} (a : Blocks L k n) (nd : I.Nodup)
    (d : Decomp I L) (c : Covers I opt) (run : Run L [g])
    (f : 21*k ≤ 5*n) : 12*g.length + 175 ≤ 25*opt.length := by
  have := many_hosts a nd d c run
  omega
end Overlap.Stars
