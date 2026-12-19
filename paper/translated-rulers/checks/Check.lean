import TranslatedRulers
import CoordinatedBlocks
import MarkWindows

open SlidingSidon

example : modulus 32 = 262144 := by decide
example : 8*32^2 = 8192 := by decide

theorem both_columns {H : ℕ} (h : 2 ≤ H) :
    ∃ p, H < p ∧ p ≤ 2*H ∧ p.Prime ∧
    ∀ w : ℕ → ℕ × ℕ, (∀ j, w j ∈ offsets H) →
      separated H 0 (modulus H) (fun i => label H p i (w (i/H))) ∧
      separated H 2 (modulus H) (fun i => label H p i (w (i/H))) := by
  obtain ⟨p,hl,hu,hp,hc⟩ := existence h
  exact ⟨p,hl,hu,hp,fun w hw =>
    ⟨hc w hw 0 (by decide) (by decide),hc w hw 2 (by decide) (by decide)⟩⟩

#print axioms SlidingSidon.independent
#print axioms SlidingSidon.odd_label
#print axioms SlidingSidon.existence
#print axioms both_columns

#print axioms SlidingSidon.Profile.incompatible
#print axioms SlidingSidon.Profile.monotone
#print axioms SlidingSidon.Profile.infinite
#print axioms SlidingSidon.Profile.coordinated

example : Marker.plenty 32 41 39 := Marker.check32.1
example : 12*32*(41-1)*41 = 629760 := by decide
example : Marker.plenty 32 67 51 := by
  unfold Marker.plenty Marker.bill
  decide

#print axioms SlidingSidon.Marker.sidon
#print axioms SlidingSidon.Marker.estimate
#print axioms SlidingSidon.Marker.moment
#print axioms SlidingSidon.Marker.translate
#print axioms SlidingSidon.Marker.colour
#print axioms SlidingSidon.Marker.extract
#print axioms SlidingSidon.Marker.assign
#print axioms SlidingSidon.Marker.uniform
#print axioms SlidingSidon.Marker.universal
#print axioms SlidingSidon.Marker.numbered
#print axioms SlidingSidon.Marker.pair_selection
