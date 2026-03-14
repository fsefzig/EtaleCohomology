import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.Sheaf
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

universe u v

open CategoryTheory MorphismProperty Limits Category Presheaf AlgebraicGeometry Scheme Opposite Functor
open Polynomial MvPolynomial Ideal

section

noncomputable abbrev R₂ := MvPolynomial (Fin 2) ℤ
noncomputable abbrev X1 : R₂ := X (0 : Fin 2)
noncomputable abbrev X2 : R₂ := X (1 : Fin 2)

noncomputable def I_m : Ideal R₂ := span ({(X1 * X2 - 1 : R₂)} : Set R₂)

noncomputable def G : Scheme := AlgebraicGeometry.Spec (CommRingCat.of  (R₂ ⧸ I_m))


noncomputable instance 𝔾ₘ_ring_hom_equiv (R : CommRingCat) : (CommRingCat.of (R₂ ⧸ I_m)).Hom R ≃ Units R := by
  have e1 : CommRingCat.Hom (CommRingCat.of (R₂ ⧸ I_m)) R ≃
        {f : R₂ →+* R | ∀ x ∈ I_m, f x = 0} :=
      { toFun := fun φ =>
          ⟨(CommRingCat.Hom.hom φ).comp (Ideal.Quotient.mk I_m), by
            intro x hx
            simp [(Ideal.Quotient.eq_zero_iff_mem).2 hx]⟩
        invFun := fun f =>
          CommRingCat.ofHom <|
            Ideal.Quotient.lift I_m f.1 (by
              intro x hx
              simpa [RingHom.mem_ker] using f.2 x hx)
        left_inv := by
          intro φ
          apply CommRingCat.Hom.ext
          exact Quotient.ringHom_ext_iff.mpr rfl
        right_inv := by
          intro f
          apply Subtype.ext
          exact rfl
          }
  have e2 : {f : R₂ →+* R | ∀ x ∈ I_m, f x = 0} ≃ Units R :=
      { toFun := fun f =>
          let hgen : f.1 (X1 * X2 - 1 : R₂) = 0 := by
            exact f.2 _ (Ideal.subset_span (by simp))
          have hmul : f.1 X1 * f.1 X2 = 1 := by
            exact sub_eq_zero.mp (by simpa [map_mul, _root_.map_sub, map_one] using hgen)
          { val := f.1 X1
            inv := f.1 X2
            val_inv := hmul
            inv_val := by simpa [mul_comm] using hmul }
        invFun := fun u =>
          let v : Fin 2 → R := fun i => if i = 0 then (u : R) else ((u⁻¹ : Units R) : R)
          let g : R₂ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) v
          have hker : I_m ≤ RingHom.ker g := by
            refine Ideal.span_le.2 ?_
            intro y hy
            rcases Set.mem_singleton_iff.mp hy with rfl
            simp [g, v, X1, X2]
          ⟨g, fun x hx => hker hx⟩
        left_inv := by
          intro f
          apply Subtype.ext
          refine MvPolynomial.ringHom_ext' ?_ ?_
          · ext n
            simp [MvPolynomial.eval₂Hom]

          simp [MvPolynomial.eval₂Hom]

        right_inv := by
          intro u
          apply Units.ext
          simp [X1] }
  exact e1.trans e2


noncomputable instance 𝔾ₘ_hom_equiv (U : Scheme)  : U.Hom G ≃ Units Γ(U,⊤) := by
  have e1' :
      Scheme.Hom U G ≃
        (Opposite.op Γ(U, ⊤) ⟶ Opposite.op (CommRingCat.of (R₂ ⧸ I_m))) := by
    simpa [G] using
      (ΓSpec.adjunction.homEquiv U (Opposite.op (CommRingCat.of (R₂ ⧸ I_m)))).symm
  have e1 :
      Scheme.Hom U G ≃ CommRingCat.Hom (CommRingCat.of (R₂ ⧸ I_m)) Γ(U, ⊤) :=
    e1'.trans Quiver.Hom.opEquiv.symm
  exact e1.trans (𝔾ₘ_ring_hom_equiv (R := Γ(U, ⊤)))

end section

section

variable (n : Nat)

noncomputable def J : Ideal ℤ[X] := span ({((X: ℤ[X])^n - 1 )} : Set ℤ[X])

noncomputable def μ := AlgebraicGeometry.Spec (CommRingCat.of (ℤ[X]⧸(J n)))


noncomputable instance μ_ring_hom_equiv (R : CommRingCat) {n : ℕ} [NeZero n] : (CommRingCat.of (ℤ[X] ⧸ (J n))).Hom R ≃ rootsOfUnity n R := by
  have e1 : CommRingCat.Hom (CommRingCat.of (ℤ[X] ⧸ (J n))) R ≃
        {f : ℤ[X] →+* R | ∀ x ∈ (J n), f x = 0} :=
      { toFun := fun φ => ⟨(CommRingCat.Hom.hom φ).comp (Ideal.Quotient.mk (J n)), by
            intro x hx
            simp [(Ideal.Quotient.eq_zero_iff_mem).2 hx]⟩
        invFun := fun f =>
          CommRingCat.ofHom <|
              Ideal.Quotient.lift (J n) f.1 (by
                intro x hx
                simpa [RingHom.mem_ker] using f.2 x hx)
        left_inv := by
          intro φ
          apply CommRingCat.Hom.ext
          exact Quotient.ringHom_ext_iff.mpr rfl
        right_inv := by
          intro f
          apply Subtype.ext
          exact rfl
          }

  have e2 : {f : ℤ[X] →+* R | ∀ x ∈ (J n), f x = 0} ≃ rootsOfUnity n R :=
         {toFun := fun f =>
          let hgen : (f.1 X)^n - 1 = 0 := by
            rw[← map_one f.1, ← map_pow, ← map_sub f.1]
            exact f.2 _ (Ideal.subset_span (by simp))
          by refine rootsOfUnity.mkOfPowEq (f.1 X) (sub_eq_zero.mp hgen)
          invFun := fun u =>
          let g : ℤ[X] →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) u.val
          have : J n ≤ RingHom.ker g := by
            refine Ideal.span_le.2 ?_
            intro y hy
            rcases Set.mem_singleton_iff.mp hy with rfl
            simp[g]
            apply (sub_eq_zero).mpr
            apply (mem_rootsOfUnity' n _).mp
            exact u.2
          ⟨g, fun x hx => this hx⟩

          left_inv := by
            intro f
            apply Subtype.ext
            refine Polynomial.ringHom_ext' ?_ ?_
            · ext n; simp
            simp
          right_inv := by
            intro f
            apply Subtype.ext
            simp [rootsOfUnity.mkOfPowEq, Units.ofPowEqOne, Units.ofPow, Units.leftOfMul]
            }
  exact e1.trans e2


noncomputable instance μ_hom_equiv (U : Scheme) {n : ℕ} [NeZero n]: U.Hom (μ n) ≃ rootsOfUnity n Γ(U,⊤) := by
  have e1' :
        Scheme.Hom U (μ n) ≃
          (Opposite.op Γ(U, ⊤) ⟶ Opposite.op (CommRingCat.of (ℤ[X] ⧸ (J n)))) := by
      simpa [μ] using
        (ΓSpec.adjunction.homEquiv U (Opposite.op (CommRingCat.of (ℤ[X] ⧸ (J n))))).symm
  have e1 :
        Scheme.Hom U (μ n) ≃ CommRingCat.Hom (CommRingCat.of (ℤ[X] ⧸ (J n))) Γ(U, ⊤) :=
      e1'.trans Quiver.Hom.opEquiv.symm

  exact e1.trans (μ_ring_hom_equiv (R := Γ(U, ⊤)))

end section

section

variable (X : Scheme.{u})

noncomputable instance subcanonical_etale : etaleTopology.Subcanonical := sorry

noncomputable abbrev f_u {U V : Schemeᵒᵖ} (f : U ⟶ V) : Units (Γ.obj U) →* Units (Γ.obj V) :=
  Units.map ((Γ.map f).hom)

noncomputable abbrev 𝔾ₘ_val' : Schemeᵒᵖ ⥤ CommGrpCat where
          obj U := {
            carrier := Units (Γ.obj U),
            str := Units.instCommGroupUnits
          }
          map f := CommGrpCat.ofHom (f_u f)
          map_id := by exact fun X ↦ rfl
          map_comp := by exact fun {X Y Z} f g ↦ rfl

noncomputable def 𝔾ₘ_val :  Schemeᵒᵖ ⥤ AddCommGrpCat.{u} := 𝔾ₘ_val' ⋙ commGroupAddCommGroupEquivalence.functor

noncomputable instance 𝔾ₘ_RepresentableBy : RepresentableBy (𝔾ₘ_val ⋙ (forget AddCommGrpCat)) G  where
  homEquiv := by
    intro U
    simp[𝔾ₘ_val, CategoryTheory.forget, _root_.Additive]
    exact 𝔾ₘ_hom_equiv U
  homEquiv_comp := by
    intro U V f g
    rfl

theorem isSheaf_𝔾ₘ : IsSheaf etaleTopology 𝔾ₘ_val := by
  sorry

noncomputable instance 𝔾ₘ : Sheaf etaleTopology AddCommGrpCat.{u} where
  val := 𝔾ₘ_val
  cond := isSheaf_𝔾ₘ


lemma μ_natural {U V : Schemeᵒᵖ} (f : U ⟶ V) (n : ℕ) (x : rootsOfUnity n (Γ.obj U)) : ((f_u f) (x : Units (Γ.obj U))) ^ n = 1 := by
  calc
   (f_u f (x : Units (Γ.obj U))) ^ n = (f_u f) ((x : Units (Γ.obj U)) ^ n) := by
     exact Eq.symm (map_pow (f_u f) (x : Units (Γ.obj U)) n)
    _ = (f_u f) 1 := by
     congr
     exact (x.2 : (x : Units (Γ.obj U)) ^ n = 1)
    _ = 1 := by exact MonoidHom.map_one (f_u f)


noncomputable abbrev μ_val' (n: ℕ) : Schemeᵒᵖ ⥤ CommGrpCat where
          obj U := CommGrpCat.of (rootsOfUnity n (Γ.obj U))
          map f := CommGrpCat.ofHom ({
            toFun := fun x => ⟨(f_u f).restrict (rootsOfUnity n (Γ.obj _)) x, μ_natural f n x⟩
            map_one' := by
              apply Subtype.ext
              simpa using (map_one ((f_u f).restrict (rootsOfUnity n (Γ.obj _))))
            map_mul' := by
              intro x y
              apply Subtype.ext
              simpa using (map_mul ((f_u f).restrict (rootsOfUnity n (Γ.obj _))) x y)
          })
          map_id := by exact fun X ↦ rfl
          map_comp := by exact fun {X Y Z} f g ↦ rfl

noncomputable def μ_val (n : ℕ) : Schemeᵒᵖ ⥤ AddCommGrpCat := μ_val' n ⋙ commGroupAddCommGroupEquivalence.functor


noncomputable def μ_RepresentableBy_μ (n : ℕ) [NeZero n]: RepresentableBy (μ_val n ⋙ (forget AddCommGrpCat)) (μ n)  where
  homEquiv := by intro U; exact μ_hom_equiv U

  homEquiv_comp := by
    intro U V f g
    dsimp[f_u, μ_val, CategoryTheory.forget]
    ext
    rfl


theorem isSheaf_μ (n : ℕ) : IsSheaf etaleTopology (μ_val n) := by sorry


noncomputable instance μ_sheaf (n : ℕ) : Sheaf etaleTopology AddCommGrpCat where
  val := μ_val n
  cond := isSheaf_μ n

end section
