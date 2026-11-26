import Cartan.Geometry.Manifold.VectorField.Related
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Naturality of the Lie bracket
-/


open scoped ContDiff Manifold
open VectorField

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
  {n : ℕ∞ω}
  (V W : Π (x : M), TangentSpace I x) (V' W' : Π (x : M'), TangentSpace I' x)

variable (x : M)
#check mlieBracket I V W

theorem naturality_LieBracket (hF : MDiff F)
    (h1 : MRelated I I' F V V') (h2 : MRelated I I' F W W') :
    MRelated I I' F (mlieBracket I V W) (mlieBracket I' V' W') := by
  rw [characterization_of_MRelated _ _ hF] at h1 h2 ⊢
  intro f hf p
  specialize h1 f hf p
  specialize h2 f hf p
  -- [VectorField.fderiv_apply_lieBracket_of_isSymmSndFDerivAt]
  sorry
