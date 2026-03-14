import EtaleCohomology.Kummer.AdjoinRootEtale

universe u v

open CategoryTheory MorphismProperty Limits Category Presheaf AlgebraicGeometry Scheme Opposite Functor

open MvPolynomial

section

variable {n: ℕ} {U : Scheme.{u}} {s : Γ(U,⊤)} (hn : IsUnit (n:Γ(U,⊤))) (hs : IsUnit s)

noncomputable abbrev R (x) := (U.local_affine x).choose_spec.choose

noncomputable abbrev res (s : Γ(U,⊤)) (x : U) : (R x) := (ΓSpecIso (R x)).hom (Hom.appTop (U.affineCover.f x) s)


noncomputable def AdjoinRoot_EtaleCover {R : CommRingCat} {s : R} (hn : IsUnit (n : R)) (hs: IsUnit s):
  Cover (Scheme.precoverage @Etale) (Spec R) :=
  let Z := AlgebraicGeometry.Spec (CommRingCat.of (AdjoinRoot (f n s)))

  let f : Z ⟶ Spec R := AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap R (AdjoinRoot (f n s))))

  have hf1 : @Etale Z (Spec R) f := by
    rw[Etale.eq_smoothOfRelativeDimension_zero]
    apply HasRingHomProperty.Spec_iff.mpr
    apply RingHom.locally_of
    · exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso
    have instStdSmooth :=
      AdjoinRoot_std_smooth hn hs
    rw [RingHom.IsStandardSmoothOfRelativeDimension]
    convert instStdSmooth
    ext r x
    rw[Algebra.smul_def]
    rfl

  have hf2 : Surjective f := by
    rw [AlgebraicGeometry.surjective_iff]
    dsimp[f]
    rw [AlgebraicGeometry.Spec.map_base]
    have  instFullyFaithful := AdjoinRootFaithfullyFlat hn hs
    exact @PrimeSpectrum.comap_surjective_of_faithfullyFlat _ _ _ _ _ instFullyFaithful

  Cover.mkOfCovers PUnit
    (fun _ => Z)
    (fun _ ↦ f)
    (fun x ↦ ⟨PUnit.unit,by apply hf2.surj⟩)
    (fun _ ↦ hf1)



lemma hs' (hs : IsUnit s) (x: U) : IsUnit (res s x : (R x)) := RingHom.isUnit_map _ (RingHom.isUnit_map _ hs)

lemma hn' (hn : IsUnit (n:Γ(U,⊤))) (x : U) : IsUnit (n : R x) := by
    have h1 : (ΓSpecIso (R x)).hom (Hom.appTop (U.affineCover.f x) n) = n:= by simp [ConcreteCategory.hom]; exact map_natCast (ΓSpecIso (R x)).hom.hom' n
    rw[← h1]
    exact RingHom.isUnit_map _ (RingHom.isUnit_map _ hn)

noncomputable abbrev W (x : U) : Cover.{u, u} (Scheme.precoverage @Etale) (Spec.{u} (R x)) :=
  AdjoinRoot_EtaleCover (hn' hn x) (hs' hs x)


lemma EtaleCovering_of_affineCover: U.affineCover.presieve₀ ∈ (Scheme.precoverage @Etale).coverings U := by
    refine (ofArrows_mem_precoverage_iff @Etale).mpr ?_
    constructor
    · exact U.affineCover.exists_eq
    · infer_instance

noncomputable abbrev 𝒰 : Cover.{u} (Scheme.precoverage @Etale) U := ⟨U.affineCover.1, EtaleCovering_of_affineCover⟩


noncomputable def AdjoinRoot_Global_Covering: Cover.{u} (Scheme.precoverage @Etale) U :=
  (𝒰.bind fun x => W hn hs x)


lemma AdjoinRoot_lift_global {n: ℕ} {U : Scheme} {s : Γ(U,⊤)} (hn : IsUnit (n:Γ(U,⊤))) (hs : IsUnit s):
  ∀ x, ∃ t, t^n = Hom.appTop ((AdjoinRoot_Global_Covering hn hs).f x) s := by

  intro x

  let R := (U.local_affine x.1).choose_spec.choose

  let s' := (ΓSpecIso R).hom (Hom.appTop (𝒰.f x.1) s)

  have h := AdjoinRoot_lift_affine (R := R) n s'
  obtain ⟨t, ht⟩ := h

  have h2 : algebraMap (R.carrier) (AdjoinRoot (f n s'))
  = ConcreteCategory.hom (CommRingCat.ofHom ((algebraMap (R.carrier) (AdjoinRoot (f n s'))))) := by exact
    rfl

  use ((ΓSpecIso (CommRingCat.of (AdjoinRoot (f n s')))).inv t)

  calc (ConcreteCategory.hom (ΓSpecIso (CommRingCat.of (AdjoinRoot (f n s')))).inv) t ^ n
    _ = (ConcreteCategory.hom (ΓSpecIso (CommRingCat.of (AdjoinRoot (f n s')))).inv) ((algebraMap (↑R) (AdjoinRoot (f n s'))) s') := by
        rw[← map_pow ((ConcreteCategory.hom (ΓSpecIso (CommRingCat.of (AdjoinRoot (f n s')))).inv))]
        rw[ht]
    _ = Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap (↑R) (AdjoinRoot (f n s'))))) ((ΓSpecIso R).inv s') := by
      rw[h2]
      rw[← ConcreteCategory.comp_apply _ _ s']
      simp[ΓSpecIso_inv_naturality]
    _ =
    (ConcreteCategory.hom (Hom.appTop ((AdjoinRoot_Global_Covering hn hs).f x))) s := by
      simp[s', AdjoinRoot_Global_Covering, AdjoinRoot_EtaleCover]
      rfl

end section

section

variable {X : Scheme} {U : X.Etale} {n: ℕ} (hn : IsUnit (n:Γ(U.left,⊤))) {s : Γ(U.left,⊤)} (hs : IsUnit s)

@[simp]
noncomputable instance
  AdjoinRoot_CoverOver : Cover.Over X (AdjoinRoot_Global_Covering hn hs) where
  over := fun x => OverClass.ofHom (((AdjoinRoot_Global_Covering hn hs).f x) ≫ (U.hom))
  isOver_map := by intro j; simp; rfl

lemma OverEtale_of_AdjoinRoot : ∀ j, Etale ((AdjoinRoot_Global_Covering hn hs).X j ↘ X) := fun j =>
   (Etale.iff_smoothOfRelativeDimension_zero _).mpr
   (@smoothOfRelativeDimension_comp 0 0 _ _ ((AdjoinRoot_Global_Covering hn hs).f j) _
    U.hom ((Etale.iff_smoothOfRelativeDimension_zero _).mp ((AdjoinRoot_Global_Covering hn hs).map_prop j)) ((Etale.iff_smoothOfRelativeDimension_zero _).mp U.prop))


noncomputable def AdjoinRoot_Sieve :=
  Sieve.generate ((AdjoinRoot_Global_Covering hn hs).toPresieveOverProp (OverEtale_of_AdjoinRoot hn hs))


lemma AdjoinRoot_mem_smallEtaleTopology : (AdjoinRoot_Sieve hn hs) ∈  X.smallEtaleTopology U := by
  apply (mem_smallGrothendieckTopology U (AdjoinRoot_Sieve hn hs)).mpr
  use AdjoinRoot_Global_Covering hn hs; use AdjoinRoot_CoverOver hn hs; use OverEtale_of_AdjoinRoot hn hs
  simp[AdjoinRoot_Sieve]
  exact Sieve.le_generate ((AdjoinRoot_Global_Covering hn hs).toPresieveOverProp (OverEtale_of_AdjoinRoot hn hs))

noncomputable def AdjoinRoot_Sieve_Etale : X.smallEtaleTopology U := ⟨AdjoinRoot_Sieve hn hs, AdjoinRoot_mem_smallEtaleTopology hn hs⟩


end section
