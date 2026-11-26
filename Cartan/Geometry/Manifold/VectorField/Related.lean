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
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  (F : M → M')
  (V : Π (x : M), TangentSpace I x) (V' : Π (x : M'), TangentSpace I' x)

variable (I I') in
def MRelated : Prop := ∀ p : M, mfderiv I I' F p (V p) = V' (F p)
