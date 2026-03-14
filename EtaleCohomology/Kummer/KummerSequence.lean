import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.AlgebraicGeometry.Sites.Small
import Mathlib.CategoryTheory.Sites.Sieves
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.Precoverage
import Mathlib.Algebra.Category.Grp.Kernels

import EtaleCohomology.Kummer.Presheaves

import EtaleCohomology.Kummer.AdjoinRootCover

universe u v

open CategoryTheory MorphismProperty Limits Category Presheaf AlgebraicGeometry Scheme Opposite Functor


-- results on abelian sheaves
section

variable (X: Scheme.{u})

--will be contained next PR by J.R.
noncomputable instance : Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := by sorry

noncomputable abbrev forget_smallEtale : X.Etale ⥤ Scheme :=  (Etale.forget X) ⋙ (Over.forget (X:Scheme))

--similar universe issue, should be solved by some PR as the Abelian instance
noncomputable instance : IsContinuous (forget_smallEtale X) X.smallEtaleTopology etaleTopology := sorry

noncomputable def forget_smallEtale_restrict (X : Scheme) := sheafPushforwardContinuous (forget_smallEtale X) AddCommGrpCat.{u} X.smallEtaleTopology etaleTopology

end section


section

noncomputable def 𝔾ₘ_pow (n : ℕ) : 𝔾ₘ ⟶ 𝔾ₘ where
  val := {
    app U := AddCommGrpCat.ofHom (nsmulAddMonoidHom n)
    naturality := by
      intro X Y f
      ext x
      simpa using (AddMonoidHom.map_nsmul (MonoidHom.toAdditive (f_u f)) x n).symm }


noncomputable abbrev μ_to_gm_app (n : ℕ) (U: Schemeᵒᵖ) : (μ_sheaf n).val.obj U ⟶ (𝔾ₘ).val.obj U :=
commGroupAddCommGroupEquivalence.functor.map (CommGrpCat.ofHom ((Subgroup.subtype (rootsOfUnity _ _))))


noncomputable def i (n : ℕ) : μ_sheaf n ⟶ 𝔾ₘ where
  val := {
    app := μ_to_gm_app n
    naturality := by
      intro X Y f
      rfl
  }

noncomputable def KummerSequence (X : Scheme) (n : ℕ) : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) where
  X₁ := (forget_smallEtale_restrict X).obj (μ_sheaf n)
  X₂ := (forget_smallEtale_restrict X).obj 𝔾ₘ
  X₃ := (forget_smallEtale_restrict X).obj 𝔾ₘ
  f := (forget_smallEtale_restrict X).map (i n)
  g := (forget_smallEtale_restrict X).map (𝔾ₘ_pow n)
  zero := by ext U x; exact x.2

lemma KummerSequence_left_exact (X:Scheme) (n: ℕ) : Mono (KummerSequence X n).f := by
  apply CategoryTheory.Sheaf.mono_of_injective
  intro U s t h
  dsimp [KummerSequence, forget_smallEtale_restrict, i] at *
  exact Subtype.coe_inj.1 h


lemma KummerSequence_val_exact (X : Scheme) (n : ℕ) : ((KummerSequence X n).map (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})).Exact := by
  let C := X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}
  letI : CategoryWithHomology C := CategoryTheory.categoryWithHomology_of_abelian
  let S : ShortComplex C :=
  ((KummerSequence X n).map (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}))

  apply ShortComplex.exact_of_f_is_kernel
  apply evaluationJointlyReflectsLimits
  intro U

  have happU : S.f.app U ≫ S.g.app U = 0 := NatTrans.congr_app S.zero U
  have hkerU : (KernelFork.ofι (S.f.app U) happU) ≅ AddCommGrpCat.kernelCone (S.g.app U) :=
    Iso.refl (KernelFork.ofι (S.f.app U) happU)

  have hlimU : IsLimit (KernelFork.ofι (S.f.app U) happU) := (AddCommGrpCat.kernelIsLimit _).ofIsoLimit hkerU

  let hppU : parallelPair S.g 0 ⋙ (CategoryTheory.evaluation _ _).obj U ≅ (parallelPair (S.g.app U) 0):=
    Limits.parallelPairIsoMk (Iso.refl _) (Iso.refl _) (rfl) (AddCommGrpCat.ext (congrFun rfl))

  let hCones := Limits.Cones.postcomposeEquivalence hppU

  have castConeIso : hCones.functor.obj (((CategoryTheory.evaluation X.Etaleᵒᵖ AddCommGrpCat).obj U).mapCone (KernelFork.ofι S.f S.zero))
    ≅ (KernelFork.ofι (S.f.app U) happU) := by
    dsimp [hCones]
    refine Limits.Cones.ext (Iso.refl (S.X₁.obj U)) ?_
    rintro (zero | one)
    · simp [hppU]
    simp
    exact happU.symm


  exact Limits.IsLimit.ofConeEquiv hCones (IsLimit.ofIsoLimit hlimU castConeIso.symm)


--Follows easily after PR
lemma KummerSequence_exact (X:Scheme.{u}) (n: Nat) : (KummerSequence X n).Exact := by
  haveI := fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}
    --exact reflects_exact_of_faithful (Forgetful to Presheaf X) (kummer_sequence X n) kummer_val_exact
  sorry

--impose n ≠ 0 to avoid dealing with the empty scheme
lemma KummerSequence_right_exact {X : Scheme} {n : ℕ} (hnzero : n ≠ 0) (hn : IsUnit (n : Γ(X, ⊤))) : Epi (KummerSequence X n).g :=
have : Presheaf.IsLocallySurjective X.smallEtaleTopology (KummerSequence X n).g.val := by
   refine {
    imageSieve_mem := by
      intro U s

      have hn' : IsUnit (n : Γ(U.left, ⊤)) := by
        have : Γ.map (op U.hom) n = (n : Γ(U.left, ⊤)) := map_natCast (Hom.appTop U.hom).hom' n
        rw [← this]
        exact (RingHom.isUnit_map (CommRingCat.Hom.hom (Γ.map (Opposite.op U.hom))) hn)

      let 𝒰 : (X.smallEtaleTopology U) := AdjoinRoot_Sieve_Etale hn' (s.isUnit)
      have h : 𝒰.val ≤ Presheaf.imageSieve (KummerSequence X n).g.val s := by
        refine (Sieve.generate_le_iff _ _).mpr ?_
        apply Presieve.ofArrows_le_iff.mpr
        intro i

        let g := (AdjoinRoot_Global_Covering hn' (s.isUnit)).f i
        have s' : IsUnit (Scheme.Γ.map (op g) (s.val)) := RingHom.isUnit_map _ s.isUnit
        have hlift : ∃ a : Units Γ((AdjoinRoot_Global_Covering hn' (s.isUnit)).X i, ⊤), a^n = s'.unit  := by
          have h := AdjoinRoot_lift_global hn' s.isUnit i
          obtain ⟨a, ha⟩ := h
          have a_un : IsUnit a := (Units.ofPow s'.unit a hnzero ha).isUnit
          exact ⟨a_un.unit, Units.ext ha⟩

        obtain ⟨a, ha⟩ := hlift
        use a
        change ((nsmulAddMonoidHom n :
          Additive (_) →+ Additive (_)) (a : Additive (_))) = _
        change ((powMonoidHom n a : _) : Additive _) = _
        dsimp [powMonoidHom]
        rw[ha]
        exact Units.ext rfl

      exact GrothendieckTopology.superset_covering X.smallEtaleTopology h 𝒰.prop
  }

Sheaf.epi_of_isLocallySurjective (KummerSequence X n).g

--impose n ≠ 0 to avoid dealing with the empty scheme.
noncomputable instance KummerSequence_ShortExact {n : ℕ} (X : Scheme) (hnzero : n ≠ 0) (hn : IsUnit (n : Γ(X, ⊤))) :
                       ShortComplex.ShortExact (KummerSequence X n) where
                         exact := KummerSequence_exact X n
                         mono_f := KummerSequence_left_exact X n
                         epi_g := KummerSequence_right_exact hnzero hn

-- I didn't know if this should be an instance or theorem
theorem KummerTheorem {n : ℕ}(X:Scheme) (hnzero : n ≠ 0) (hn : IsUnit (n : Γ(X, ⊤))) : (KummerSequence X n).ShortExact :=
    KummerSequence_ShortExact X hnzero hn
