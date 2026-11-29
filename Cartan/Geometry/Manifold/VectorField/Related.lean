import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Definition of F-relatedness

## Main definitions

Let `F : M → M'`, `V` a vector field on `M` and `V'` a vector field on `M'`.

* `MRelated`: `V` and `V'` are `F`-related if `dF_p (V_p) = V'_{F_p}`.

## Main results

## TODO

* define `MRelatedAt` and `MRelatedOn`
Basic API:
* `MRelated id V V`
* composition (chain rule)
* linearity (lemmas for 0, + and ·)
* if `mfderiv F p` is invertible, then relatedness is equivalent to
  V_p = mpullback F V' p (this is our note on how this def relates to mathlib)
-/

open scoped ContDiff Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H]
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : M → M'}
  {V : Π (x : M), TangentSpace I x} {V' : Π (x : M'), TangentSpace I' x}

-- note. in the definition we dont ask for F to be Cn bc mfderiv doesnt
-- but in practice we will often need this
variable (I I' F V V') in
def MRelated : Prop := ∀ p : M, mfderiv I I' F p (V p) = V' (F p)



--- this probably needs extra hypothesis (SeparatingDual?)
--- and in general i think it doesnt actually make sense
variable (V V') in
lemma characterization_of_MRelated (hF : MDiff F) :
    MRelated I I' F V V' ↔
      ∀ f : M' → 𝕜, MDiff f →
      ∀ p : M, d% (f ∘ F) p (V p) = d% f (F p) (V' (F p)) := by
  constructor
  · intro h f hf p
    rw [mvfderiv_comp_apply p (hf (F p)) (hF p), h]
  · intro h p
    have (a b : TangentSpace I' (F p)) : a = b ↔ ∀ f : M' → 𝕜, MDiff f →
      ∀ p : M', d% f p a = d% f p b := by
      constructor
      · intro h' _ _ _
        rw [h']
      · intro h'
        sorry


    sorry
