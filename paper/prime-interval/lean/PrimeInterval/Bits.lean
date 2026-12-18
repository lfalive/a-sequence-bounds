import Mathlib

open Finset
open scoped Classical
namespace PrimeInterval

def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r+1 =>
    let a := stripe d r
    a ||| (a <<< (d <<< r))

def layers (d a : ℕ) : ℕ → ℕ
  | 0 => a
  | r+1 =>
    let x := layers d a r
    x ||| (x <<< (d <<< r))

def expandOnce (d j : ℕ) :=
  let h := 1 <<< (24-j)
  let y := d &&& layers (52*h) ((1 <<< h)-1) j
  y ||| ((d ^^^ y) <<< (25*h))

def runExpand (d start : ℕ) : ℕ → ℕ
  | 0 => d
  | j+1 => expandOnce (runExpand d start j) (start+j)

def offsetDepth (d : ℕ) := Nat.log2 (33554432/d)+1

def residueAt (u j : ℕ) := (j+1+(2*j+3)-(u % (2*j+3))) % (2*j+3)

def markAt (u j : ℕ) :=
  let d := 2*j+3
  if d ≤ 64 || Nat.gcd d (Nat.factorial 64) == 1 then
    stripe d (offsetDepth d) <<< residueAt u j else 0

def marksAt (u a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => marksAt u a j ||| markAt u (a+j)

def seedAt (u b : ℕ) : ℕ :=
  let r := (1 <<< 33554432)-1
  let s := (List.range b).foldl (fun m j => m ||| marksAt u (128*j) 128) 1
  r ^^^ (r &&& s)

def goodAt (u bits a : ℕ) := (bits &&& marksAt u a 128) == 0

open Lean Elab Term
elab "segmentCandidate" : term => return Lean.mkRawNatLit (seedAt 243269632 92)

elab "expandCandidate " name:ident " fromBit " s:num " countBits " t:num : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo name
  let some (.defnInfo di) := (← getEnv).find? n | throwError "constant expected"
  let some v := di.value.rawNatLit? | throwError "numeral expected"
  return Lean.mkRawNatLit (runExpand v s.getNat t.getNat)

end PrimeInterval
