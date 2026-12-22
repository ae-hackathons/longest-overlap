import LengthEight.LayerBound
open List
namespace Overlap.Ordered
open Stars Stars.Passage Stars.Exchange
variable {I L M J : Bag} {a b v x g opt : W} {F : W → Nat} {T : List Account}
set_option maxHeartbeats 2000000

def flank (l r : Nat) := (23-l) + (r-23)

def floorCost (F : W → Nat) (x : W) :=
  min (mass F x) (12*x.length - flank (F (pre x)) (F (post x)))

theorem join_floor {p q r j k : Nat} (s : p ≤ 46) (t : q ≤ 46) (u : r ≤ 46)
    (l : 8 ≤ j) (m : 8 ≤ k) :
    min (25*(j+k-6)+p-(150+r)) (12*(j+k-6)-flank p r) ≤
    min (25*j+p-(150+q)) (12*j-flank p q) +
    min (25*k+q-(150+r)) (12*k-flank q r) := by
  unfold flank
  omega

theorem floor_join (h : Lift6 F) (l : 8 ≤ (a++v).length) (r : 8 ≤ (v++b).length)
    (u : v.length=6) :
    floorCost F (a++v++b) ≤ floorCost F (a++v) + floorCost F (v++b) := by
  have w := join_floor (h.1 (pre (a++v))) (h.1 v) (h.1 (post (v++b))) l r
  have f : pre (a++v++b) = pre (a++v) := pre_append _ _ (by omega)
  have g : post (a++v++b) = post (v++b) := by rw [append_assoc,post_append _ _ (by omega : 6 ≤ (v++b).length)]
  have i : post (a++v) = v := by rw [post_append _ _ (by omega)];simp [post,u]
  have j : pre (v++b) = v := by rw [pre_append _ _ (by omega)];exact take_of_length_le (by omega)
  have z : (a++v++b).length = (a++v).length + (v++b).length - 6 := by simp [u];omega
  unfold floorCost mass
  rw [f,g,i,j,z]
  exact w

theorem floor_mono (t : Stage 6 L M) (h : Lift6 F) (l : Long L) :
    pay (floorCost F) M ≤ pay (floorCost F) L := by
  induction t with
  | perm p => exact Nat.le_of_eq (pay_perm p.symm)
  | trans t _ i j => exact Nat.le_trans (j (t.long l)) (i l)
  | join a v b L e =>
    have u := floor_join h (l _ (mem_cons_self ..)) (l _ (mem_cons_of_mem _ (mem_cons_self ..))) e
    simp only [pay,map_cons,sum_cons];omega

theorem charge_flank {a : Account} (l : ∀ a ∈ T, 8 ≤ a.word.length)
    (nd : (T.map Account.word).Nodup) (m : MaxAt 5 (T.map Account.word))
    (s : T.Pairwise Safe) (i : a ∈ T) :
    flank (price T (pre a.word)) (price T (post a.word)) ≤ 6*a.cost + risk6 a.word := by
  have h := l _ i
  have k : (pre a.word).length=6 := by simp [pre];omega
  have e := (price_spec T (pre a.word)).2.2 (ask T a) (ask_le h)
    ⟨a,i,_,suffix_refl _,take_prefix 6 _,by rw [k];decide,by rw [k];omega⟩
  have left : 23 - price T (pre a.word) ≤ inP T a := by
    unfold ask leftPrice at e;omega
  have right : price T (post a.word) - 23 ≤ outP T a + risk6 a.word := by
    obtain ⟨_,t,_⟩ := price_spec T (post a.word)
    rcases t with t|⟨b,j,u,f,g,d,z⟩
    · omega
    have su := f.trans (show post a.word <:+ a.word from drop_suffix ..)
    have bb := rebate_bound s nd i j su g
    have r := check_cross h (l _ j) d su g (by
      intro n
      exact (both_of_mem m _ (mem_map_of_mem i) _ (mem_map_of_mem j) n).1 _ su g)
    unfold ask at z
    unfold rightPrice at r
    omega
  have k : inP T a + outP T a ≤ funds a.l + funds a.r := share_cost ..
  unfold funds at k
  unfold flank Account.cost
  repeat' first | omega | split at k

theorem funded_bound (l : Long M) (m : MaxAt 5 M) (t : Run M [g]) :
    ∃ F, Lift6 F ∧ 12*g.length ≤ pay (floorCost F) M + pay risk6 M := by
  obtain ⟨T,e,s,q⟩ := ledger t
  have u : ∀ a ∈ T, 8 ≤ a.word.length := fun _ i => l _ (e ▸ mem_map_of_mem i)
  have h := price_lift u
  have nd : (T.map Account.word).Nodup := by rw [e];exact unique5 m l
  have mx : MaxAt 5 (T.map Account.word) := by rw [e];exact m
  refine ⟨price T,h,?_⟩
  have b : ∀ A : List Account, A ⊆ T →
      12*letters A ≤ pay (floorCost (price T)) (A.map Account.word) +
        pay risk6 (A.map Account.word) + 6*total Account.cost A := by
    intro A
    induction A with
    | nil => simp [letters,total]
    | cons a A ih =>
      intro sub
      have i := sub (mem_cons_self ..)
      have := charge_piece u nd mx s i
      have := charge_flank u nd mx s i
      have := mass_eq h (u _ i)
      specialize ih (fun _ m => sub (mem_cons_of_mem _ m))
      simp only [pay,letters,total,map_cons,sum_cons] at ih ⊢
      rw [floorCost]
      omega
  have k := b T (fun _ i => i)
  rw [e] at k
  unfold letters at k
  omega
end Overlap.Ordered
