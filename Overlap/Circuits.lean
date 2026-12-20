import Overlap.Words
open List
namespace Overlap
variable {d t i k : Nat} {u v a b c e : W}

theorem rotate (hu : u.length = k) (hv : v.length = k)
    (f : u++a = b++v) (g : v++c = e++u) :
    (windows k (u++a++c)).Perm (windows k (v++c++a)) := by
  rw [f,g,cut b c hv,cut e a hu,← f,← g]
  exact perm_append_comm

def B (d t i : Nat) := R d ++ Q d t i
@[simp] theorem lenB (d t i : Nat) : (B d t i).length = K d t := by simp [B,K];omega

theorem decompose :
    (windows (K d t) (H d t ++ Good d t i)).Perm
    (windows (K d t) (H d t ++ P d t i) ++ windows (K d t) (B d t i ++ Q d t i)) := by
  let U := Z t ++ R d ++ [2]
  let V := [2] ++ R d
  have f : H d t ++ Good d t i = U ++ B d t i ++ Q d t i ++ V := by
    simp [Good,U,V,H,P,B,Q]
  have g : H d t ++ P d t i = U ++ B d t i ++ V := by simp [U,V,H,P,B,Q]
  have s : B d t i ++ Q d t i = (R d ++ [tag i] ++ Z t) ++ B d t i := by
    simp [B,Q]
  rw [f,g,append_assoc (U ++ _),cut U _ (lenB ..),cut U _ (lenB ..),←append_assoc (B ..),
    s,cut _ V (lenB ..),append_assoc (windows ..)]
  exact perm_append_comm.append_left _

theorem toLeft :
    (windows (K d t) (H d t ++ P d t i)).Perm (windows (K d t) (Left d t i)) := by
  let v := D d ++ Q d t i ++ [2] ++ A d
  let a := Q d t i ++ [2] ++ A d
  have hv : v.length = K d t := by simp [v,K];omega
  have f : H d t ++ a = (Z t ++ R d ++ [2] ++ A d ++ [0]) ++ v := by
    simp [v,a,H,R,J]
  have g : v ++ J d = (D d ++ [tag i]) ++ H d t := by simp [v,Q,H,R]
  simpa [Left,H,P,Q,R,a,v] using rotate (lenH d t) hv f g

theorem toRight :
    (windows (K d t) (B d t i ++ Q d t i)).Perm (windows (K d t) (Right d t i)) := by
  let v := J d ++ J d ++ Q d t i ++ [tag i]
  have hv : v.length = K d t := by simp [v,K];omega
  have f : B d t i ++ [tag i] = [1] ++ v := by simp [v,B,R,A]
  have g : v ++ (Z t ++ R d) = (J d ++ J d ++ [tag i] ++ Z t) ++ B d t i := by
    simp [v,B,Q]
  simpa [Right,v,Q] using rotate (lenB d t i) hv f g

def Master (d t : Nat) (ids : List Nat) := H d t ++ (ids.map (Good d t)).flatten
def Live (d t : Nat) (ids : List Nat) := ids.flatMap (Pieces d t)
theorem master_perm (ids : List Nat) :
    (windows (K d t) (Master d t ids)).Perm ((Live d t ids).flatMap (windows (K d t))) := by
  induction ids with
  | nil =>
    simp [Master,Live,short (Nat.le_of_eq (lenH d t))]
  | cons i ids ih =>
    have f : Master d t (i::ids) =
        (H d t ++ Q d t i ++ [tag i]) ++ H d t ++ (ids.map (Good d t)).flatten := by
      simp [Master,Good,P]
    rw [f,cut _ _ (lenH d t)]
    have p := (decompose (d:=d) (t:=t) (i:=i)).trans (toLeft.append toRight)
    simpa only [Master,Live,flatMap_cons,flatMap_append,flatMap_nil,append_nil,
      Pieces,Good,P,append_assoc,singleton_append] using p.append ih
end Overlap
