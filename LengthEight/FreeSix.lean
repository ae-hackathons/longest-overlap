import LengthEight.Library
open List
namespace Overlap.Stars.Cuts
set_option maxRecDepth 4096

def apart0 (b c : W) : Bool := hit b c 7 == 0 && hit c b 7 == 0

def billBound (h a b c : W) : Nat :=
  let l := max (hit b h 7) (hit c h 7)
  let r := max (hit h b 7) (hit h c 7)
  let i := max (hit b a 7) (hit c a 7)
  let j := max (hit a b 7) (hit a c 7)
  let p := hit h a 7
  let q := hit a h 7
  max (l+r+i+j) (max (p+q) (max p q + min j l + min i r))

def inspect (v : W) : Bool :=
  let P := pool v
  P.all fun b => P.all fun c => !apart0 b c ||
    ((cuts v).all (fun h => (cuts (v.take 4)).all (fun a => decide (4 ≤ billBound h a b c))) &&
      P.all (fun d => !apart0 b d || !apart0 c d ||
       ((cuts v).all (fun h => (cuts (v.take 4)).all (fun a =>
        decide (5 ≤ max (billBound h a b c) (max (billBound h a c d) (billBound h a b d))))) &&
        P.all (fun e => !apart0 b e || !apart0 c e || !apart0 d e))))

set_option maxHeartbeats 15000000 in
theorem free_check : bases.all inspect = true := by decide +kernel

end Overlap.Stars.Cuts
