module

public import MarkBand
public import Mathlib.Tactic.Choose

/-! Select from finite lists with the two simultaneous separation conditions. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace SlidingSidon.Marker

variable {p H i j n x y z t : ℕ}
variable [Fact p.Prime]

variable [NeZero (p-1)] {e : Colour p → ℕ} {g : Colour p}
variable {f : ℕ → ℕ} {S : Finset ℕ} {L : ℕ → Finset (Colour p)}
variable {u : ℕ → Colour p} {t : ℕ → Space p}

lemma rigid {a b c d : ℕ} (he : ∀ x, g^(e x)=x) (hw : 2 ≤ H)
    (hu : Separate H L S u)
    (hr : ∀ i ∈ S, realizes H i (f i) (t (i/H)+mark e (u i)))
    (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ha₁ : x ≤ a) (hb₁ : x < b) (hc₁ : x < c)
    (ha₂ : a < x+H) (hb₂ : b < x+H) (hc₂ : c < x+H)
    (hd : d=0 ∨ d=2) :
    f x+f a+d*(b+c) ≠ f b+f c+d*(x+a) := by
  intro hf
  obtain ⟨r,hr₀,rx,sx⟩ := hr x hx
  have hmark : mark e (u x)+mark e (u a) = mark e (u b)+mark e (u c) := by
    obtain ⟨s,hs,ra,sa⟩ := hr a ha
    obtain ⟨l,hl,rb,sb⟩ := hr b hb
    obtain ⟨k,hk,rc,sc⟩ := hr c hc
    refine Prod.ext ?_ ?_
    · exact extract (t:=fun i => (t i).1) (z:=fun i => (mark e (u i)).1)
        hw ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ hr₀ hs hl hk rx ra rb rc hd hf
    exact extract (t:=fun i => (t i).2) (z:=fun i => (mark e (u i)).2)
      hw ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ hr₀ hs hl hk sx sa sb sc hd hf
  exact (sidon he hmark).elim (hu.distinct x hx b hb hb₁ hb₂)
    (hu.distinct x hx c hc hc₁ hc₂)

def region (H p i : ℕ) [NeZero (p-1)] [Fact p.Prime] (A : Finset ℕ) : Finset (Space p) :=
  univ.filter fun z => ∃ q ∈ A, realizes H i q z

theorem assign {A : ℕ → Finset ℕ} {k : ℕ}
    (hw : 2 ≤ H) (hp : plenty H p k)
    (hz : ∀ i ∈ S, p*k ≤ (region H p i (A i)).card)
    (hc : ∀ j, (S.filter fun i => i/H=j).card ≤ H) :
    ∃ f : ℕ → ℕ, (∀ i ∈ S, f i ∈ A i) ∧
      ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, x ≤ a → x < b → x < c →
        a < x+H → b < x+H → c < x+H → ∀ d : ℕ, d=0 ∨ d=2 →
        f x+f a+d*(b+c) ≠ f b+f c+d*(x+a) := by
  obtain ⟨g,e,he⟩ := exists_map p
  let Z (i : ℕ) := region H p i (A i)
  have hh (j : ℕ) : ∃ t, ∀ i ∈ S.filter (fun i => i/H=j), H ≤ (menu e (Z i) t).card :=
    translate he hp (hc j) (fun _ h => hz _ (mem_filter.mp h).1)
  choose t ht using hh
  let F (i : ℕ) := menu e (Z i) (t (i/H))
  have hm : ∀ i ∈ S, H ≤ (F i).card :=
    fun i hi => ht _ i (mem_filter.mpr ⟨hi,rfl⟩)
  obtain ⟨u,hu⟩ := colour (by omega) hm
  have hs (i : ℕ) (hi : i ∈ S) :
      ∃ y ∈ A i, realizes H i y (t (i/H)+mark e (u i)) :=
    (mem_filter.mp (menu_iff.mp (hu.pick i hi))).2
  choose! f hf using hs
  refine ⟨f,fun i hi => (hf i hi).1,?_⟩
  intro x hx a ha b hb c hc ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ d hd
  exact rigid he hw hu (t:=t) (fun i hi => (hf i hi).2)
    hx ha hb hc ha₁ hb₁ hc₁ ha₂ hb₂ hc₂ hd

end SlidingSidon.Marker
