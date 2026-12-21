import LengthEight.Family8
open List
namespace Overlap
def AtMost8 (P : Bag → Prop) (a b : Nat) :=
  ∀ (I : Bag) (opt g : W), I.Nodup → (∀ w ∈ I, w.length = 8) →
    P I → Covers I opt → Run I [g] → b*g.length ≤ a*opt.length

def Exact8 (P : Bag → Prop) (a b : Nat) :=
  AtMost8 P a b ∧ ∀ p q : Nat, 0 < q → p*b < q*a →
    ∃ (I : Bag) (opt g : W), I.Nodup ∧ (∀ w ∈ I, w.length = 8) ∧ P I ∧
      Covers I opt ∧ (∀ v, Covers I v → opt.length ≤ v.length) ∧
      Run I [g] ∧ 0 < opt.length ∧ p*opt.length < q*g.length

namespace Eight

theorem sharp_class {P : Bag → Prop} (all : ∀ r, 0 < r → P (input r))
    (upper : AtMost8 P 25 12) : Exact8 P 25 12 := by
  refine ⟨upper,?_⟩
  intro p q _ h
  let r := p*7+1
  have pos : 0 < r := by unfold r;omega
  obtain ⟨nd,_,u,⟨opt,c,l,m,_⟩,⟨g,j,t,_⟩⟩ := family_exact r pos
  refine ⟨_,opt,g,nd,u,all _ pos,c,m,j,by omega,?_⟩
  have e := Nat.mul_le_mul_left r (show p*12+1 ≤ q*25 from h)
  rw [Nat.mul_add r (p*_) 1,Nat.mul_one] at e
  rw [l,t,Nat.mul_add p,Nat.mul_left_comm p r,Nat.mul_left_comm q r]
  unfold r at *;omega

def Palette (I : Bag) := Balanced I ∧ (∀ w ∈ I, Allowed w) ∧
  (∀ z : Nat → Nat, (∀ j, z j ≤ 2) → bill z I ≤ 52*I.length)

theorem input_mem (r : Nat) : Palette (input r) := by
  have q : (input r).Perm ((range r).flatMap pool) := by_blocks _
  refine ⟨closed_windows (closed_master _),?_,?_⟩
  · intro x m
    obtain ⟨i,_,g⟩ := mem_flatMap.mp (q.mem_iff.mp m)
    exact ⟨i,g⟩
  · intro z f
    rw [bill_perm z q,q.length_eq,block_bill z f]
    exact Nat.le_refl _

theorem palette_exact : Exact8 Palette 25 12 := by
  apply sharp_class (fun r _ => input_mem r)
  rintro I opt g nd u ⟨b,h,t⟩ c run
  have l := unrestricted_order nd u b h t run
  have v : I ⊆ windows 7 opt := fun _ m => win_iff.mpr ⟨u _ m,c _ m⟩
  have p := sublen nd v
  rw [size] at p
  omega

theorem unrestricted_iff : Exact8 (fun _ => True) 25 12 ↔
    ¬ ∃ I opt g, Beats I opt g := by
  constructor
  · rintro ⟨a,_⟩ ⟨I,opt,g,nd,u,c,r,h⟩
    exact Nat.not_lt.mpr (a _ _ _ nd u trivial c r) h
  · intro h
    apply sharp_class (fun _ _ => trivial)
    intro I opt g nd u _ c r
    exact Nat.le_of_not_lt (fun l => h ⟨I,opt,g,nd,u,c,r,l⟩)
end Eight
end Overlap
