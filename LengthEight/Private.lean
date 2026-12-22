import LengthEight.Five
open List
namespace Overlap.Stars
open Cuts
set_option maxHeartbeats 500000

/-- A symbol that must balance within this group.
    Only overlaps of lengths 3 through 5 matter here. -/
def BalancedAt (m : Nat) (T : List Account) :=
  ∀ v : W, m ∈ v → 3 ≤ v.length → v.length ≤ 5 →
    total (tokenL v) T = total (tokenR v) T

variable {m : Nat} {h a b : Account} {u v w : W} {f : Nat → Nat}

def fifthRows : List (W × W × W) := [
  ([0,0,1,0,0,0,1,3],[0,0,1,3],[0,0,0,1,3]),
  ([0,0,0,1,0,0,0,3],[0,0,0,3],[0,0,0,3,0]),
  ([0,1,1,1,0,1,1,3],[0,1,1,3],[1,1,3,0,1])]

def PrivateFive (m : Nat) (x y z : W) :=
  ∃ r ∈ fifthRows, ∃ f : Nat → Nat, f 3 = m ∧
    ∃ u ∈ cuts r.1, ∃ v ∈ cuts r.2.1, ∃ w ∈ cuts r.2.2,
      x = u.map f ∧ y = v.map f ∧ z = w.map f

def signal (v w : W) (p : Nat) := decide (3 ≤ p ∧ 3 ∈ w.take p ∧
    v.drop (v.length-p) = w.take p ∧ (w.take p).length = p)

def fifthTest (u v w : W) :=
  let p := hit v w 7
  let q := hit w v 7
  decide (u.length = 15 ∧ v.length = 11 ∧ w.length = 12 ∧ 5 ≤ p+q) &&
    (decide (5 < p+q) || decide (5 < hit u v 7 + hit v u 7 + hit u w 7 + hit w u 7)
      || signal v w p || signal w v q)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem fifthCheck : fifthRows.all (fun r => (cuts r.1).all fun u =>
    (cuts r.2.1).all fun v => (cuts r.2.2).all fun w => fifthTest u v w) = true := by
  decide +kernel

theorem token_conflict (eq : BalancedAt m [h,a,b]) (i : h.cost = 0)
    (k : a.cost+b.cost = 5) (s : m ∈ v) (l : 3 ≤ v.length)
    (p : v <:+ a.word) (q : v <+: b.word) (d : v.length = cap a b) :
    False := by
  unfold Account.cost at i k
  unfold cap at d
  specialize eq v s l (by omega)
  have e : a.r = v.length ∨ b.l = v.length := by omega
  rcases e with E|E
  · have g : h.l ≠ v.length := by omega
    have j : a.l ≠ v.length := by omega
    have o : b.l ≠ v.length := by omega
    simp [total,tokenL,tokenR,g,j,o,E,p] at eq
    omega
  · have g : h.r ≠ v.length := by omega
    have j : a.r ≠ v.length := by omega
    have o : b.r ≠ v.length := by omega
    simp [total,tokenL,tokenR,g,j,o,E,q] at eq

theorem signal_conflict (eq : BalancedAt m [h,a,b]) (i : h.cost = 0)
    (k : a.cost+b.cost = 5) (j : f 3 = m) (x : a.word = v.map f) (y : b.word = w.map f)
    (d : hit v w 7 = cap a b) (s : signal v w (hit v w 7) = true) : False := by
  obtain ⟨l,e,t,len⟩ := of_decide_eq_true s
  have suf := drop_suffix (v.length - hit v w 7) v
  rw [t] at suf
  apply token_conflict (v:=(w.take (hit v w 7)).map f) eq i k
  · rw [←j]
    exact mem_map_of_mem e
  · rw [length_map,len];exact l
  · rw [x];exact suf.map f
  · rw [y];exact (take_prefix ..).map f
  · rw [length_map,len,d]

theorem private_paid (p : PrivateFive m h.word a.word b.word) (s : [h,a,b].Pairwise Safe)
    (eq : BalancedAt m [h,a,b]) : Paid [h,a,b] 0 := by
  obtain ⟨row,e,f,j,u,l,v,k,w,o,x,y,z⟩ := p
  have t := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp
    (all_eq_true.mp fifthCheck row e) u l) v k) w o
  obtain ⟨c,t⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨hu,av,bw,lo⟩ := of_decide_eq_true c
  have ha := (pairwise_cons.mp s).1 a (by simp)
  have hb := (pairwise_cons.mp s).1 b (by simp)
  have ab := (pairwise_cons.mp (pairwise_cons.mp s).2).1 b (by simp)
  unfold Safe at ha hb ab
  rw [x,y] at ha
  rw [x,z] at hb
  rw [y,z] at ab
  have ua := hit_le ha.1 7
  have au := hit_le ha.2 7
  have ub := hit_le hb.1 7
  have bu := hit_le hb.2 7
  have vw := hit_le ab.1 7
  have wv := hit_le ab.2 7
  have ca := caps h a
  have cb := caps h b
  have cc := caps a b
  simp [Paid,letters,total,x,y,z,hu,av,bw]
  by_cases g : 6 ≤ h.cost+a.cost+b.cost
  · omega
  exfalso
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with ((big|big)|r)|r
  · omega
  · omega
  · exact signal_conflict eq (by omega) (by omega) j y z (by omega) r
  have eq' : BalancedAt m [h,b,a] := by
    intro v i l d
    have r := eq v i l d
    simp only [total,map_cons,sum_cons,map_nil,sum_nil] at r ⊢
    omega
  exact signal_conflict eq' (by omega) (by omega) j z y (by omega) r
end Overlap.Stars
