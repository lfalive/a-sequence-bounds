import PrimeInterval.Arithmetic
import PrimeInterval.Word

open Finset
open scoped Classical
noncomputable section
namespace PrimeInterval

def test :=
  let z := segment25 * segment25
  tallTest z 33554432 24 100000 &&
  tallTest z 67108864 24 100000 &&
  tallTest z 16777216 23 22000 &&
  tallTest z 100663296 23 22000 &&
  tallTest z 117440512 22 22000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem checked : test = true := by decide +kernel

end PrimeInterval
