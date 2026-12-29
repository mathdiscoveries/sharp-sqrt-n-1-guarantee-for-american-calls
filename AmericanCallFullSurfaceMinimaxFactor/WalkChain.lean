/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Markov chains with finitely many branches

`exists_finite_branch_chain` gives, on one probability space, a chain that at each step picks one
of finitely many branches, with probabilities that depend on the time and the current state. Every
path follows the branches, without an exceptional null set. The space of the choices comes from the
Ionescu-Tulcea theorem in Mathlib.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Finset Preorder

/-- The chain behind the lattice walk. `F n` is the information of the first `n` choices. The last
clause is the Markov property, in the form used for all the mean values of the walk. The
integrability clause holds because each `F n` has finitely many atoms. -/
theorem exists_finite_branch_chain {S B : Type} [Fintype B] [Nonempty B] (s₀ : S)
    (w : ℕ → S → B → ℝ) (hw0 : ∀ n s b, 0 ≤ w n s b) (hw1 : ∀ n s, ∑ b, w n s b = 1)
    (next : ℕ → S → B → S) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → S) (F : ℕ → MeasurableSpace Ω),
      (∀ n, F n ≤ m) ∧ Monotone F ∧ (∀ ω, X 0 ω = s₀) ∧
      (∀ n ω, ∃ b, X (n + 1) ω = next n (X n ω) b) ∧
      (∀ n (α : Type) (_ : MeasurableSpace α) (f : S → α), Measurable[F n] fun ω => f (X n ω)) ∧
      (∀ n (A : Ω → ℝ), Measurable[F n] A → Integrable A P) ∧
      ∀ n (A : Ω → ℝ) (f : S → ℝ), Measurable[F n] A →
        ∫ ω, A ω * f (X (n + 1) ω) ∂P =
          ∫ ω, A ω * ∑ b, w n (X n ω) b * f (next n (X n ω) b) ∂P := by
  classical
  let _ : MeasurableSpace B := ⊤
  have : DiscreteMeasurableSpace B := ⟨fun _ => trivial⟩
  let b₀ : B := Classical.arbitrary B
  -- the state after `n` steps as a function of the choices
  let st : ℕ → (ℕ → B) → S := fun n ω => Nat.rec s₀ (fun j s => next j s (ω (j + 1))) n
  have st_succ : ∀ n ω, st (n + 1) ω = next n (st n ω) (ω (n + 1)) := fun n ω => rfl
  have st_congr : ∀ n (ω ω' : ℕ → B), (∀ i ≤ n, ω i = ω' i) → st n ω = st n ω' := by
    intro n
    induction n with
    | zero => intro ω ω' _; rfl
    | succ n ih =>
      intro ω ω' h
      rw [st_succ, st_succ, ih ω ω' fun i hi => h i (by lia), h (n + 1) le_rfl]
  let ext : ∀ n, ((i : Iic n) → B) → ℕ → B := fun n h i =>
    if hi : i ≤ n then h ⟨i, mem_Iic.2 hi⟩ else b₀
  have hext : ∀ n ω, st n (ext n (frestrictLe n ω)) = st n ω := by
    intro n ω
    refine st_congr n _ _ fun i hi => ?_
    simp [ext, hi]
  let ν : ℕ → S → Measure B := fun n s => ∑ b, ENNReal.ofReal (w n s b) • Measure.dirac b
  have hν : ∀ n s, IsProbabilityMeasure (ν n s) := by
    intro n s
    refine ⟨?_⟩
    simp only [ν, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hw0 n s b, hw1, ENNReal.ofReal_one]
  have hνi : ∀ n s (f : B → ℝ), ∫ b, f b ∂ν n s = ∑ b, w n s b * f b := by
    intro n s f
    simp only [ν]
    rw [integral_finsetSum_measure fun b _ =>
      Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 n s b), smul_eq_mul]
  let κ : (n : ℕ) → Kernel ((i : Iic n) → B) B := fun n =>
    ⟨fun h => ν n (st n (ext n h)), Measurable.of_discrete⟩
  have : ∀ n, IsMarkovKernel (κ n) := fun n => ⟨fun h => hν n _⟩
  let P : Measure (ℕ → B) := Kernel.trajMeasure (X := fun _ => B) (Measure.dirac b₀) κ
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let F : ℕ → MeasurableSpace (ℕ → B) := fun n =>
    MeasurableSpace.comap (frestrictLe (π := fun _ => B) n) inferInstance
  have hF : ∀ n, F n ≤ MeasurableSpace.pi := fun n => (measurable_frestrictLe n).comap_le
  have hfac : ∀ n (A : (ℕ → B) → ℝ), Measurable[F n] A →
      ∃ A' : ((i : Iic n) → B) → ℝ, ∀ ω, A ω = A' (frestrictLe n ω) := by
    intro n A hA
    obtain ⟨A', -, h⟩ := hA.exists_eq_measurable_comp
    exact ⟨A', fun ω => congrFun h ω⟩
  refine ⟨ℕ → B, inferInstance, P, hP, st, F, hF, ?_, fun ω => rfl,
    fun n ω => ⟨ω (n + 1), rfl⟩, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [F]
    rw [← frestrictLe₂_comp_frestrictLe hij, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_frestrictLe₂ hij).comap_le
  · intro n α _ f
    have : (fun ω => f (st n ω)) = (fun h => f (st n (ext n h))) ∘ frestrictLe n := by
      funext ω; simp [hext]
    rw [this]
    exact Measurable.of_discrete.comp (comap_measurable _)
  · intro n A hA
    obtain ⟨A', hA'⟩ := hfac n A hA
    have : A = A' ∘ frestrictLe n := funext hA'
    rw [this, ← integrable_map_measure (by fun_prop) (by fun_prop)]
    have : IsProbabilityMeasure (P.map (frestrictLe n)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hP
    exact Integrable.of_finite
  · intro n A f hA
    obtain ⟨A', hA'⟩ := hfac n A hA
    have key := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => B) (μ₀ := Measure.dirac b₀) (κ := κ) (a := n)
    have : IsProbabilityMeasure (P.map (frestrictLe n)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 hP
    let φ : ((i : Iic n) → B) × B → ℝ := fun p =>
      A' p.1 * f (next n (st n (ext n p.1)) p.2)
    have h1 : ∫ ω, A ω * f (st (n + 1) ω) ∂P =
        ∫ p, φ p ∂(P.map fun x => (frestrictLe n x, x (n + 1))) := by
      rw [integral_map (by fun_prop) (Measurable.of_discrete.aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [φ, hext, hA' ω, st_succ]
    have h2 : ∫ ω, A ω * ∑ b, w n (st n ω) b * f (next n (st n ω) b) ∂P =
        ∫ h, (∫ b, φ (h, b) ∂κ n h) ∂(P.map (frestrictLe n)) := by
      rw [integral_map (by fun_prop) (Measurable.of_discrete.aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have : κ n (frestrictLe n ω) = ν n (st n ω) := by
        change ν n (st n (ext n (frestrictLe n ω))) = _
        rw [hext]
      simp only [this, hνi, φ, hext, hA' ω, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, ← key, Measure.integral_compProd Integrable.of_finite]

end AmericanCallFullSurfaceMinimaxFactor
