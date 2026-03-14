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
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.Morphisms.Etale

universe u v

open CategoryTheory MorphismProperty Limits Category Presheaf AlgebraicGeometry Scheme Opposite Functor

section

open MvPolynomial Ideal Algebra

variable {R : Type u}[CommRing R] {s:R} {n : ℕ} (hn : IsUnit (n : R)) (hs : IsUnit s)
abbrev ι := Unit

private noncomputable def v (n : ℕ)(s : R) : ι → (MvPolynomial ι R) := fun _ => (X 0)^n - MvPolynomial.C s

private noncomputable def I (n : ℕ)(s: R) :=  (Ideal.span <| Set.range (v n s))

private noncomputable def t (n : ℕ)(s : R) : (MvPolynomial ι R)⧸ (I n s) → (MvPolynomial ι R) :=
  Function.surjInv Ideal.Quotient.mk_surjective

noncomputable abbrev f (n : ℕ) (s : R) : Polynomial R := (Polynomial.X)^n - (Polynomial.C s)

noncomputable abbrev S := AdjoinRoot (f n s)

noncomputable instance : CommRing (AdjoinRoot (f n s)) := inferInstance

noncomputable instance : Algebra R (AdjoinRoot (f n s)) := inferInstance


private lemma mem_I (x : MvPolynomial ι R) : x ∈ I n s ↔ ∃ g,  ((X 0)^n - MvPolynomial.C s)* g = x := by
  have hv : Set.range (v n s) = {(X 0)^n - MvPolynomial.C s} := by simp[v]
  have : Ideal.span {(X 0)^n - MvPolynomial.C s} = Ideal.span {(X 0)^n - MvPolynomial.C s} * ⊤ := by simp
  simp only [I, hv]
  simpa [this] using
    (@Ideal.mem_span_singleton_mul (MvPolynomial ι R) _ x ((X 0)^n - MvPolynomial.C s) ⊤)

private lemma hnzero (hn : IsUnit (n : R)) [Nontrivial R] : n ≠ 0 := by
      by_contra h
      have : (n : R) = 0 := by rw[h]; exact AddMonoidWithOne.natCast_zero
      have h2 := IsUnit.ne_zero hn
      contradiction


private lemma f_monic (hn : IsUnit (n : R))[Nontrivial R] : (f n s).Monic := by
  simp[f]
  refine Polynomial.leadingCoeff_X_pow_sub_C ?_
  refine Nat.zero_lt_of_ne_zero (hnzero hn)


noncomputable instance Quotient_iso_AdjoinRoot (n : ℕ) (s : R) : ((MvPolynomial ι R)⧸ (I n s)) ≃ₐ[R] (AdjoinRoot (f n s)) := by
  let base_map : MvPolynomial ι R →ₐ[R] AdjoinRoot (f n s) :=
    AlgHom.comp (Ideal.Quotient.mkₐ R (Ideal.span {f n s})) (MvPolynomial.pUnitAlgEquiv R)
  have hI : I n s = RingHom.ker base_map.toRingHom := by
    ext a
    constructor
    · intro h
      show (Ideal.Quotient.mkₐ R (Ideal.span {f n s})) (MvPolynomial.pUnitAlgEquiv R a) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have : Ideal.span {f n s} = Ideal.span {f n s} * ⊤ := by simp
      rw[this]
      apply (@Ideal.mem_span_singleton_mul (Polynomial R) _ (MvPolynomial.pUnitAlgEquiv R a) (f n s) ⊤).mpr
      obtain ⟨g, hg⟩ := (mem_I a).mp h
      use (pUnitAlgEquiv R) g
      exact ⟨by simp, by simp[f, hg.symm]⟩
    intro h
    simp only[base_map] at h
    apply Ideal.Quotient.eq_zero_iff_mem.mp at h
    rw[mem_I]
    have : Ideal.span {f n s} = Ideal.span {f n s} * ⊤ := by simp
    rw[this] at h
    obtain ⟨g, hg⟩ := (@Ideal.mem_span_singleton_mul (Polynomial R) _ ((MvPolynomial.pUnitAlgEquiv R a)) (f n s) ⊤).mp h
    use (MvPolynomial.pUnitAlgEquiv R).symm g
    have : (MvPolynomial.pUnitAlgEquiv R).symm (f n s) = ((X 0 ^ n - C s) : MvPolynomial ι R):= by simp[f]
    rw[← this, ← map_mul, hg.2]
    exact ((pUnitAlgEquiv R).left_inv a)
  rw[hI]
  refine quotientKerAlgEquivOfSurjective ?_
  intro x
  have : ∃ y,  x = (Ideal.Quotient.mkₐ R _) y := by
    obtain ⟨y, hy⟩ := Quotient.mkₐ_surjective R (Ideal.span {f n s}) x
    exact ⟨y, hy.symm⟩
  obtain ⟨p, hy⟩ := this
  use (MvPolynomial.pUnitAlgEquiv R).symm p
  simp only[base_map, hy]
  refine (DFunLike.congr_arg (Quotient.mkₐ R (Ideal.span {f n s})) ?_)
  exact (pUnitAlgEquiv R).right_inv p


theorem AdjoinRoot_Nontrivial [Nontrivial R] (hn : n ≠ 0) (hs : s ≠ 0) : Nontrivial (AdjoinRoot (f n s)) := by
    simp only[AdjoinRoot]
    refine Ideal.Quotient.nontrivial_iff.mpr ?_
    refine (ne_top_iff_one (Ideal.span {f n s})).mpr ?_
    intro h
    have : Ideal.span {f n s} = Ideal.span {f n s} * ⊤ := by simp
    rw[this] at h
    apply (@Ideal.mem_span_singleton_mul (Polynomial R) _ 1 (f n s) ⊤).mp at h
    rcases h with ⟨g, ⟨hg1,hgf⟩⟩

    have hdeg : ((f n s) * g).degree = 0 := by
      rw[hgf]
      exact Polynomial.degree_one

    by_cases hgz: g ≠ 0

    · have hdeg' : n + g.natDegree ≤ ((f n s) * g).degree  := by
        refine @Polynomial.le_degree_of_ne_zero R (n + g.natDegree) _ _ ?_
        have hgdeg: g.natDegree = g.degree := Eq.symm (Polynomial.degree_eq_natDegree hgz)
        have hprod : ((f n s) * g).coeff ((n + g.natDegree)) = g.leadingCoeff := by
          rw[Polynomial.mul_eq_sum_sum]
          have : (f n s).support = {0 , n} := by
            ext x
            simp
            constructor
            · contrapose!
              intro hx
              simp[hx, Polynomial.coeff_C]
            · intro hx
              dsimp[f]
              rcases hx with h1 | h2
              · simp[h1, hn.symm]
                exact hs
              simp[h2, Polynomial.coeff_C_ne_zero hn]

          rw[this]
          have : (∑ i ∈ {0, n}, g.sum fun j a ↦ (Polynomial.monomial (i + j)) ((f n s).coeff i * a))
            = (Polynomial.X)^n * g - (Polynomial.C s) * g := by
            simp [f, Polynomial.sum]
            rw[Finset.sum_pair]
            rw[Polynomial.coeff_C_zero, Polynomial.coeff_C_ne_zero hn]
            simp[hn.symm]
            simp_rw [← Polynomial.C_mul_monomial]
            rw [← Finset.mul_sum]
            have hcoeff : ∀ (x : g.support), g.coeff x = (1 : R) * (g.coeff x) := fun x => (one_mul (g.coeff x)).symm
            have : ∑ x ∈ g.support, (Polynomial.monomial (n + x)) (g.coeff x)
              =  (∑ x ∈ g.support, (Polynomial.monomial n 1) * ((Polynomial.monomial x) (g.coeff x)))  := by
                apply Finset.sum_congr rfl
                intro x hx
                rw[hcoeff ⟨x,hx⟩]
                simp [Polynomial.monomial_mul_monomial]
            rw[this]
            rw [← Finset.mul_sum]
            rw[← Polynomial.as_sum_support, Polynomial.monomial_one_right_eq_X_pow]
            ring_nf

            exact hn.symm
          rw[this]
          simp
          rw[← Polynomial.monomial_one_right_eq_X_pow]
          rw [add_comm, Polynomial.coeff_monomial_mul, Polynomial.coeff_natDegree]
          have hcoeff0 : g.coeff (g.natDegree + n) = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            exact Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hn)
          simp [hcoeff0]
        rw[hprod]
        exact Polynomial.leadingCoeff_ne_zero.mpr hgz
      have : ((f n s) * g).degree ≠ 0 := by
        have hpos : 0 < n + g.natDegree := Nat.lt_add_right g.natDegree (pos_iff_ne_zero.mpr hn)
        have : 0 < (f n s * g).degree := by simpa using lt_of_le_of_lt' hdeg' (mod_cast hpos)
        exact Ne.symm (ne_of_lt this)
      contradiction
    · push_neg at hgz
      have : (f n s) * g = 0 := by exact mul_eq_zero_of_right (f n s) hgz
      rw[hgf] at this
      have : (1: Polynomial R) ≠ 0 := by exact one_ne_zero
      contradiction


theorem AdjoinRootFaithfullyFlat (hn : IsUnit (n : R)) (hs : IsUnit s) : Module.FaithfullyFlat R (AdjoinRoot (f n s)) := by
  --refine Module.FaithfullyFlat.of_linearEquiv R _ (AdjoinRoot.powerBasis' hf).basis.repr
  by_cases h : Nontrivial R
  · have := AdjoinRoot_Nontrivial (hnzero hn) (hs.ne_zero)
    have hfree : Module.Free R (AdjoinRoot (f n s)) := Polynomial.Monic.free_adjoinRoot (f_monic hn)
    exact Module.FaithfullyFlat.instOfNontrivialOfFree R _

  · apply not_nontrivial_iff_subsingleton.mp at h
    have : Module.Flat R (AdjoinRoot (f n s)) := by
      refine Module.Flat.iff_lTensor_injectiveₛ.mpr ?_
      intro M i1 i2 N
      have tp1 : Subsingleton (TensorProduct R (AdjoinRoot (f n s)) N) := by exact (Module.subsingletonEquiv R (TensorProduct R (AdjoinRoot (f n s)) N) Empty).subsingleton
      intro x y hxy
      exact tp1.allEq x y

    apply (Module.FaithfullyFlat.iff_flat_and_proper_ideal R _).mpr
    constructor
    · exact this
    intro I hI
    have : I = ⊤ := by
      ext x
      have hx : x = 0 := by exact Subsingleton.eq_zero x
      rw[hx]
      simp
    contradiction


private noncomputable instance nth_root_rep (n : ℕ) (s: R) : Algebra.PreSubmersivePresentation R ((MvPolynomial ι R)⧸ (I n s)) ι ι :=
 have : ∀ x, Ideal.Quotient.mk _ ((t n s) x) = x := by apply Function.surjInv_eq
 PreSubmersivePresentation.naive (id : ι → ι) (by exact fun ⦃a₁ a₂⦄ ↦ congrFun rfl) (t n s) (this)


private lemma n_jacobi : (nth_root_rep n s).jacobiMatrix = Matrix.diagonal (fun () ↦ ((v n s) ()).pderiv ()) := by
  ext (i : Unit) (j : Unit) : 1
  simp[I, nth_root_rep, v, PreSubmersivePresentation.jacobiMatrix, PreSubmersivePresentation.differential]


private lemma n_jacobian : (nth_root_rep n s).jacobian =  Ideal.Quotient.mk _ ((MvPolynomial.C (n : R))*(X (0:ι))^(n-1)) := by
  have : ((v n s) ()).pderiv () = (MvPolynomial.C (n : R))*(X (0:ι))^(n-1) := by simp[v]
  rw[← this]
  rw[PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, n_jacobi]
  simp [show Fintype.card (nth_root_rep n s).rels = 1 from rfl]
  simp[pderiv, v]
  exact MonCat.mul_of (↑n) ((nth_root_rep n s).val PUnit.unit ^ (n - 1))


private noncomputable instance nth_root_rep_sub : SubmersivePresentation R ((MvPolynomial ι R)⧸ (I n s)) ι ι where
  __ := nth_root_rep (n : ℕ) (s: R)
  jacobian_isUnit := by
    by_cases h : Nontrivial R
    have hnzero : n ≠ 0 := by
      by_contra h
      have : (n : R) = 0 := by rw[h]; exact AddMonoidWithOne.natCast_zero
      have h2 := IsUnit.ne_zero hn
      contradiction

    obtain ⟨s', hu⟩ := IsUnit.exists_right_inv hs
    obtain ⟨n', hn⟩ := IsUnit.exists_left_inv hn

    have : Ideal.Quotient.mk (I n s) ((X 0)^n) = Ideal.Quotient.mk (_) (C s) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (X ()^n) (C s)).mpr
      simp[I]
      apply Ideal.subset_span
      use 1
      rw[v]

    have : Ideal.Quotient.mk (I n s) ((X 0)^n) = (algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s) := by
      rw[this]
      rfl

    let a := Ideal.Quotient.mk (I n s) ((MvPolynomial.C (n : R))*(X (0:ι))^(n-1))
    let b := (Ideal.Quotient.mk _ ((MvPolynomial.C (n':R))*(X 0)))*algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s'
    have : a * b = 1 := by
      calc a * b = (Ideal.Quotient.mk (I n s) ((MvPolynomial.C (n : R))*(X (0:ι))^(n-1))) *
                  (Ideal.Quotient.mk _ ((MvPolynomial.C (n':R))*(X 0)))*algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s' := by ring
                _ = Ideal.Quotient.mk (I n s) ((MvPolynomial.C (n : R))*(X (0:ι))^(n-1) * (MvPolynomial.C (n':R))*(X 0)) *
                    (algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s') := by
                      rw[← map_mul (Ideal.Quotient.mk (I n s)) _ _]
                      group
                _ = Ideal.Quotient.mk (I n s) ((MvPolynomial.C (1 : R)) * (X (0:ι))^n)
                  * (algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s'):= by
                    rw[mul_comm (MvPolynomial.C ((n : R))*(X (0:ι))^(n-1)) (MvPolynomial.C (n':R))]
                    rw[← mul_assoc,← map_mul C, hn, mul_assoc]
                    rw[mul_comm ((X (0:ι))^(n-1)) (X 0), mul_pow_sub_one hnzero (X 0)]
                _ = 1* Ideal.Quotient.mk (_) ((X 0)^n) * (algebraMap R ((MvPolynomial ι R)⧸ (I n s)) s') := by
                    rw[map_mul (Ideal.Quotient.mk (_))]
                    repeat rw[map_one]
                _ = 1 := by
                    rw[this, mul_assoc, ← map_mul, hu]
                    simp
                    exact one_mul 1

    rw [n_jacobian]
    refine IsUnit.of_mul_eq_one b this
    apply not_nontrivial_iff_subsingleton.mp at h

    have : MulActionWithZero R (MvPolynomial ι R ⧸ I n s) := by exact Module.toMulActionWithZero
    have hsub : Subsingleton (MvPolynomial ι R ⧸ I n s) := Module.subsingleton R _

    refine (@isUnit_iff_eq_one (MvPolynomial ι R ⧸ I n s) _ ?_).mpr ?_
    exact Subsingleton.eq_one (nth_root_rep n s).jacobian


noncomputable instance AdjoinRoot_SubmersivePresentation (hn : IsUnit (n : R)) (hs : IsUnit s): SubmersivePresentation R (AdjoinRoot (f n s)) ι ι :=
  Algebra.SubmersivePresentation.ofAlgEquiv (nth_root_rep_sub hn hs) (Quotient_iso_AdjoinRoot n s)

noncomputable instance AdjoinRoot_std_smooth : Algebra.IsStandardSmoothOfRelativeDimension 0 R (AdjoinRoot (f n s)) := by
   refine ⟨ι, ι, inferInstance, inferInstance, AdjoinRoot_SubmersivePresentation (hn) (hs), by simp[Presentation.dimension]⟩

noncomputable instance AdjoinRoot_Etale : Algebra.Etale R (AdjoinRoot (f n s)) :=
  @Algebra.instEtaleOfIsStandardSmoothOfRelativeDimensionOfNatNat _ _ _ _ _ (AdjoinRoot_std_smooth hn hs)


lemma AdjoinRoot_lift_affine (n : ℕ) (s : R) : ∃ t : AdjoinRoot (f n s), t^n = algebraMap R (AdjoinRoot (f n s)) s := by
  refine ⟨AdjoinRoot.root (f n s), ?_⟩
  have hroot : (f n s).eval₂ (algebraMap R (AdjoinRoot (f n s))) (AdjoinRoot.root (f n s)) = 0 := by
    simpa using AdjoinRoot.eval₂_root (f n s)
  have hpow : (AdjoinRoot.root (f n s)) ^ n - algebraMap R (AdjoinRoot (f n s)) s = 0 := by
    simpa [f] using hroot
  exact sub_eq_zero.mp hpow

end section
