import LengthEight.SixPhase
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I L M J : Bag} {a b v x g opt : W} {F : W → Nat} {T : List Account}

theorem pre_append (x y : W) (h : 6 ≤ x.length) : pre (x++y) = pre x :=
  take_append_of_le_length h

theorem post_append (x y : W) (h : 6 ≤ y.length) : post (x++y) = post y := by
  unfold post
  rw [length_append,show x.length+y.length-6=x.length+(y.length-6) by omega,←drop_drop,drop_left]

theorem joined_mass (h : Lift6 F) (l : 8 ≤ (a++v).length) (r : 8 ≤ (v++b).length)
    (u : v.length=6) :
    mass F (a++v++b) = mass F (a++v) + mass F (v++b) := by
  have p := mass_eq h l
  have q := mass_eq h r
  have s := mass_eq (x:=a++v++b) h (by rw [length_append];omega)
  rw [post_append _ _ (by omega : 6 ≤ v.length)] at p
  rw [pre_append _ _ (by omega : 6 ≤ v.length)] at q
  rw [pre_append _ _ (by omega : 6 ≤ (a++v).length),append_assoc,post_append _ _ (by omega : 6 ≤ (v++b).length)] at s
  have z : pre v = post v := by simp [pre,post,u,take_of_length_le (show v.length ≤ 6 by omega)]
  rw [z] at q
  simp only [length_append,append_assoc] at p q s ⊢
  omega

theorem conserve (t : Stage 6 L M) (h : Lift6 F) (l : Long L) : pay (mass F) L = pay (mass F) M := by
  induction t with
  | perm p => exact pay_perm p
  | trans t _ i j => exact (i l).trans (j (t.long l))
  | join a v b L e =>
    have u := joined_mass h (l _ (mem_cons_self ..)) (l _ (mem_cons_of_mem _ (mem_cons_self ..))) e
    simp only [pay,map_cons,sum_cons,u];omega

theorem unique5 (m : MaxAt 5 M) (l : Long M) : M.Nodup := by
  induction M with
  | nil => simp
  | cons w L ih =>
    obtain ⟨u,v⟩ := pairwise_cons.mp m
    refine nodup_cons.mpr ⟨?_,ih v (fun _ t => l _ (mem_cons_of_mem _ t))⟩
    intro i
    have := (u _ i).1 _ (suffix_refl _) (prefix_refl _)
    have := l _ (mem_cons_self ..)
    omega

theorem post_bound (l : Long M) (m : MaxAt 5 M) (t : Run M [g]) :
    ∃ F, Lift6 F ∧ 12*g.length ≤ pay (mass F) M + pay risk6 M := by
  obtain ⟨T,e,s,q⟩ := ledger t
  have u : ∀ a ∈ T, 8 ≤ a.word.length := fun _ i => l _ (e ▸ mem_map_of_mem i)
  have h := price_lift u
  refine ⟨price T,h,?_⟩
  have b : ∀ A : List Account, A ⊆ T →
      12*letters A ≤ pay (mass (price T)) (A.map Account.word) +
        pay risk6 (A.map Account.word) + 6*total Account.cost A := by
    intro A
    induction A with
    | nil => simp [letters,total]
    | cons a A ih =>
      intro sub
      have i := sub (mem_cons_self ..)
      have := charge_piece u (by rw [e];exact unique5 m l) (by rw [e];exact m) s i
      have := mass_eq h (u _ i)
      specialize ih (fun _ m => sub (mem_cons_of_mem _ m))
      simp only [pay,letters,total,map_cons,sum_cons] at ih ⊢
      omega
  have k := b T (fun _ i => i)
  rw [e] at k
  unfold letters at k
  omega

def Stopped (L M : Bag) := Stage 6 L M ∧ MaxAt 5 M

theorem layer_bound (nd : I.Nodup) (r : Ready I L) (s : Stopped L M)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run M [g]) :
    12*g.length + 104 ≤ 25*opt.length + pay closedCost L + pay risk6 M := by
  obtain ⟨F,h,v⟩ := post_bound (s.1.long r.1.1) s.2 run
  rw [←conserve s.1 h r.1.1] at v
  have := level_bound r nd c pos h
  have a : pay (closedFee F) L ≤ pay closedCost L := by
    clear nd r s c pos run v this
    induction L with
    | nil => simp [pay]
    | cons x L ih =>
      simp only [pay,map_cons,sum_cons] at ih ⊢
      have := closed_le h x
      omega
  omega
end Overlap.Ordered
