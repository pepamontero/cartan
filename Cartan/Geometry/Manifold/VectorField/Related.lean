import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Definition of F-relatedness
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
  (F : M → M')
  (V : Π (x : M), TangentSpace I x) (V' : Π (x : M'), TangentSpace I' x)

-- note. in the definition we dont ask for F to be Cn bc mfderiv doesnt
-- but in practice we will often need this
variable (I I') in
def MRelated : Prop := ∀ p : M, mfderiv I I' F p (V p) = V' (F p)

lemma characterization_of_MRelated (hF : MDiff F) :
    MRelated I I' F V V' ↔
      ∀ f : M' → 𝕜, MDiff f →
      ∀ p : M, d% (f ∘ F) p (V p) = d% f (F p) (V' (F p)) := by

  sorry
