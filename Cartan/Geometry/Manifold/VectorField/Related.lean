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

open scoped ContDiff Manifold Topology

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H]
  {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : M → M'}
  {V : Π (x : M), TangentSpace I x} {V' : Π (x : M'), TangentSpace I' x}

variable (I I' F V V') in
def MRelatedAt (p : M) : Prop := mfderiv I I' F p (V p) = V' (F p)

variable (I I' F V V') in
def MRelatedOn (s : Set M) : Prop := ∀ p ∈ s, MRelatedAt I I' F V V' p

-- note. in the definition we dont ask for F to be Cn bc mfderiv doesnt
-- but in practice we will often need this
variable (I I' F V V') in
def MRelated : Prop := ∀ p : M, MRelatedAt I I' F V V' p

lemma MRelated.mrelatedOn (h : MRelated I I' F V V') (s : Set M) :
    MRelatedOn I I' F V V' s :=
  fun p _ ↦ h p

lemma mrelated_iff_mrelatedOn :
    MRelated I I' F V V' ↔ MRelatedOn I I' F V V' Set.univ :=
  ⟨fun h ↦ h.mrelatedOn _, fun h p ↦ h p (by trivial)⟩

lemma MRelated.mrelatedAt (h : MRelated I I' F V V') (p : M) :
    MRelatedAt I I' F V V' p := h p

lemma mrelated_iff_mrelatedAt :
    MRelated I I' F V V' ↔ ∀ p, MRelatedAt I I' F V V' p := by rfl

lemma MRelatedOn.mono {s s' : Set M} (h : MRelatedOn I I' F V V' s)
    (hs : s' ⊆ s) : MRelatedOn I I' F V V' s' :=
  fun p hp ↦ h p (hs hp)

lemma MRelatedOn.mrelatedAt {p : M} {s : Set M} (h : MRelatedOn I I' F V V' s)
    (hp : p ∈ s) : MRelatedAt I I' F V V' p := h p hp

lemma MRelatedAt.mrelatedOn {s : Set M} (h : ∀ p ∈ s, MRelatedAt I I' F V V' p) :
    MRelatedOn I I' F V V' s := h

lemma mrelatedOn_iff_mrelatedAt {s : Set M} :
    MRelatedOn I I' F V V' s ↔ ∀ p ∈ s, MRelatedAt I I' F V V' p :=
  ⟨fun h p hp ↦ h p hp, id⟩

lemma mrelatedAt_id (p : M) : MRelatedAt I I id V V p := by
  simp [MRelatedAt]

lemma mrelatedOn_id (s : Set M) : MRelatedOn I I id V V s :=
  fun p _ ↦ mrelatedAt_id p

lemma mrelated_id : MRelated I I id V V :=
  fun p ↦ mrelatedAt_id p

variable
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {G : M' → M''}
  {V'' : Π (x : M''), TangentSpace I'' x}

lemma MRelatedAt.comp {p : M} (hF : MDiffAt F p) (hG : MDiffAt G (F p))
    (hV : MRelatedAt I I' F V V' p) (hV' : MRelatedAt I' I'' G V' V'' (F p)) :
    MRelatedAt I I'' (G ∘ F) V V'' p := by
  rwa [MRelatedAt, mfderiv_comp_apply p hG hF (V p), hV]

lemma MRelatedOn.comp {s : Set M} {t : Set M'} (hs : s.MapsTo F t)
    (hF : ∀ p ∈ s, MDiffAt F p) (hG : ∀ p ∈ t, MDiffAt G p)
    (hV : MRelatedOn I I' F V V' s) (hV' : MRelatedOn I' I'' G V' V'' t) :
    MRelatedOn I I'' (G ∘ F) V V'' s := by
  intro p hp
  exact (hV.mrelatedAt hp).comp (hF p hp) (hG (F p) (hs hp)) (hV'.mrelatedAt (hs hp))

lemma MRelated.comp (hF : MDiff F) (hG : MDiff G)
    (hV : MRelated I I' F V V') (hV' : MRelated I' I'' G V' V'') :
    MRelated I I'' (G ∘ F) V V'' := by
  intro p
  exact (hV.mrelatedAt p).comp (hF p) (hG (F p)) (hV'.mrelatedAt (F p))

lemma mrelatedAt_zero (p : M) : MRelatedAt I I' F (fun _ ↦ 0) (fun _ ↦ 0) p := by
  simp [MRelatedAt]

lemma mrelatedOn_zero (s : Set M) : MRelatedOn I I' F (fun _ ↦ 0) (fun _ ↦ 0) s := by
  simp [MRelatedOn, MRelatedAt]

lemma mrelated_zero : MRelated I I' F (fun _ ↦ 0) (fun _ ↦ 0) := by
  simp [MRelated, MRelatedAt]

variable {W : Π (x : M), TangentSpace I x} {W' : Π (x : M'), TangentSpace I' x}

lemma MRelatedAt.add {p : M}
    (hV : MRelatedAt I I' F V V' p) (hW : MRelatedAt I I' F W W' p) :
    MRelatedAt I I' F (V + W) (V' + W') p := by
  simp only [MRelatedAt, Pi.add_apply, map_add]
  rw [hV, hW]

lemma MRelatedOn.add (s : Set M)
    (hV : MRelatedOn I I' F V V' s) (hW : MRelatedOn I I' F W W' s) :
    MRelatedOn I I' F (V + W) (V' + W') s :=
  fun p hp ↦ (hV p hp).add (hW p hp)

lemma MRelated.add (hV : MRelated I I' F V V') (hW : MRelated I I' F W W') :
    MRelated I I' F (V + W) (V' + W') :=
  fun p ↦ (hV p).add (hW p)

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
