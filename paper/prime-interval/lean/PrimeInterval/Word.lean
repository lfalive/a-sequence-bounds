import PrimeInterval.Seed

open Finset
open scoped Classical
namespace PrimeInterval

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def segment5 : ℕ := expandCandidate segmentBits fromBit 0 countBits 5
theorem segmentStretch5 : segment5 = runExpand segmentBits 0 5 := by decide +kernel

def segment10 : ℕ := expandCandidate segment5 fromBit 5 countBits 5
theorem segmentStretch10 : segment10 = runExpand segment5 5 5 := by decide +kernel

def segment15 : ℕ := expandCandidate segment10 fromBit 10 countBits 5
theorem segmentStretch15 : segment15 = runExpand segment10 10 5 := by decide +kernel

def segment20 : ℕ := expandCandidate segment15 fromBit 15 countBits 5
theorem segmentStretch20 : segment20 = runExpand segment15 15 5 := by decide +kernel

def segment25 : ℕ := expandCandidate segment20 fromBit 20 countBits 5
theorem segmentStretch25 : segment25 = runExpand segment20 20 5 := by decide +kernel

end PrimeInterval
