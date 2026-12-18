import PrimeInterval.Bits

open Finset
open scoped Classical
namespace PrimeInterval

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def segmentBits : ℕ := segmentCandidate

lemma segmentTrim : segmentBits &&& ((1 <<< 33554432)-1) = segmentBits := by decide +kernel

end PrimeInterval
