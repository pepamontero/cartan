import Mathlib.Geometry.Manifold.IntegralCurve.Basic
--import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Cartan.Geometry.Manifold.VectorField.Related

/-!
Naturality of integral curves
-/

open scoped Manifold

#check IsMIntegralCurve
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  (F : M → M')
  (V : Π (x : M), TangentSpace I x) (V' : Π (x : M'), TangentSpace I' x)


lemma naturality_of_integral_curvesAt
    (h : MRelated I I' F V V') (γ : ℝ → M) (t : ℝ) (hF : MDiff F)
    (hγ : IsMIntegralCurveAt γ V t) :
    IsMIntegralCurveAt (F ∘ γ) V' t := by
  filter_upwards [hγ] with x hx
  have aux := HasMFDerivAt.comp
    (f:=γ) (g:=F) x (hf:=hx) (hg :=MDifferentiableAt.hasMFDerivAt (hF (γ x)))
  refine HasMFDerivAt.congr_mfderiv aux ?_
  refine Eq.symm (ContinuousLinearMap.ext_ring ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  rw [← h (γ x)]
  change _ = mfderiv% F (γ x) ((1 : ℝ) • V (γ x))
  rw [one_smul]

lemma naturality_of_integral_curves
    (h : MRelated I I' F V V') (γ : ℝ → M) (hF : MDiff F)
    (hγ : IsMIntegralCurve γ V) :
    IsMIntegralCurve (F ∘ γ) V' := by
  refine isMIntegralCurve_iff_isMIntegralCurveAt.mpr ?_
  intro t
  exact naturality_of_integral_curvesAt F V V' h γ t hF (IsMIntegralCurve.isMIntegralCurveAt hγ t)
