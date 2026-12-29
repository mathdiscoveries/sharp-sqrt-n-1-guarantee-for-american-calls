/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlockBounds
public import AmericanCallFullSurfaceMinimaxFactor.LocalLimit

/-!
# The input of the lattice walk

For a strike curve, variance times `0 < a < b` and `ε > 0`, `exists_walkInput` supplies the
excursion weights that `WalkInput` asks for, with a total error at most `ε` over the steps from `a`
to `b`. The weight at the lattice point `x` is a multiple of the normal density at the start of the
block. The laziness `ϖ` is chosen after the block length, and the mesh `δ` last. The local limit
theorem of the lattice walk then compares the walk with the normal density.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open Set Filter Topology

/-- The strike at step `n`. The maximum with `a / 2` keeps the variance time positive. -/
noncomputable def blockStrike (K : ℝ → ℝ) (a h : ℝ) (n : ℕ) : ℝ := K (max (n * h) (a / 2))

/-- The variance time at which the block of step `n` starts. -/
noncomputable def blockTime (h : ℝ) (n₀ L n : ℕ) : ℝ := blockStart n₀ L n * h

open Classical in
/-- The lattice index of the lower end of the excursions. Outside `[n₀, N)` there are no excursions,
and the index only has to stay below the strike. -/
noncomputable def blockLow (K y : ℝ → ℝ) (a δ h : ℝ) (n₀ L N n : ℕ) : ℤ :=
  if n₀ ≤ n ∧ n < N then ⌊Real.log (y (blockTime h n₀ L n)) / δ⌋
  else ⌊Real.log (blockStrike K a h n) / δ⌋

open Classical in
/-- The excursion weights. For a step in `[n₀, N)` they are `(1 - 4 η) ϖ δ² Θ f` at the lattice
points from the strike at the end of the block up to the log price `R`. The coefficient `Θ` and the density
`f` are taken at the start of the block. All other weights are zero. -/
noncomputable def blockWeight (K Θ : ℝ → ℝ) (ϖ δ η R : ℝ) (n₀ L N n : ℕ) (x : ℤ) : ℝ :=
  if n₀ ≤ n ∧ n < N ∧ K (blockTime (ϖ * δ ^ 2) n₀ L n + L * (ϖ * δ ^ 2)) ≤ Real.exp (x * δ) ∧
      x ≤ ⌊R / δ⌋ then
    (1 - 4 * η) * ϖ * δ ^ 2 * Θ (blockTime (ϖ * δ ^ 2) n₀ L n) *
      logDensity (blockTime (ϖ * δ ^ 2) n₀ L n) (x * δ)
  else 0

variable {c : ℝ} {K y Θ : ℝ → ℝ}

/-- What the mesh has to satisfy once the constants of `BlockBounds`, the laziness and the block
length are fixed. The last field is the conclusion of the local limit theorem. -/
structure IsFineMesh (Θ : ℝ → ℝ) (a b S η m ρ ϖ δ : ℝ) (L : ℕ) : Prop where
  laziness_pos : 0 < ϖ
  laziness_le : ϖ ≤ 1 / 4
  mesh_pos : 0 < δ
  mesh_le_one : δ ≤ 1
  mesh_le : δ ≤ η
  mesh_le_length : δ ≤ ρ
  step_le : ϖ * δ ^ 2 ≤ ρ
  step_le_time : ϖ * δ ^ 2 ≤ a / 2
  rate_mul : ∀ v ∈ Icc (a / 2) (b + 1), Θ v * (2 * δ) ≤ η * m / 2
  tanh_ge : (1 - η) * (δ / 2) ≤ Real.tanh (δ / 2)
  steps_pos : 0 < L
  length_le : L * (ϖ * δ ^ 2) ≤ 2 * ρ
  local_limit : ∀ n : ℕ, a / 2 ≤ n * (ϖ * δ ^ 2) → n * (ϖ * δ ^ 2) ≤ b + 1 → ∀ i : ℤ, |i * δ| ≤ S →
    |latticeLaw ϖ δ n i - δ * logDensity (n * (ϖ * δ ^ 2)) (i * δ)| ≤ η * m * δ

section
variable {a b R S F η m ω ρ ϖ δ : ℝ} {L n₀ N : ℕ}

/-- Where the times of an active step lie, for all estimates below. -/
theorem block_times (hB : BlockBounds K y Θ a b R S F η m ω ρ) (hM : IsFineMesh Θ a b S η m ρ ϖ δ L)
    (hn₀ : a / 2 ≤ n₀ * (ϖ * δ ^ 2)) (hN : N * (ϖ * δ ^ 2) ≤ b) {n : ℕ} (h1 : n₀ ≤ n) (h2 : n < N) :
    a / 2 ≤ blockTime (ϖ * δ ^ 2) n₀ L n ∧ blockTime (ϖ * δ ^ 2) n₀ L n ≤ n * (ϖ * δ ^ 2) ∧
      ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) ≤ blockTime (ϖ * δ ^ 2) n₀ L n + L * (ϖ * δ ^ 2) ∧
      ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) ≤ b ∧
      blockTime (ϖ * δ ^ 2) n₀ L n + L * (ϖ * δ ^ 2) ≤ b + 1 := by
  have h0 : 0 < ϖ * δ ^ 2 := mul_pos hM.laziness_pos (pow_pos hM.mesh_pos 2)
  have e1 : (n₀ : ℝ) ≤ blockStart n₀ L n := by exact_mod_cast Nat.le_add_right _ _
  have e2 : (blockStart n₀ L n : ℝ) ≤ n := by exact_mod_cast blockStart_le h1
  have e3 : ((n + 1 : ℕ) : ℝ) ≤ (blockStart n₀ L n : ℝ) + L := by
    exact_mod_cast lt_blockStart_add (n₀ := n₀) (n := n) hM.steps_pos
  have e4 : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast h2
  have e5 : (n : ℝ) ≤ N := by exact_mod_cast h2.le
  have := hM.length_le
  have := hB.ρ_le
  unfold blockTime
  have f1 := mul_le_mul_of_nonneg_right e1 h0.le
  have f2 := mul_le_mul_of_nonneg_right e2 h0.le
  have f3 := mul_le_mul_of_nonneg_right e3 h0.le
  have f4 := mul_le_mul_of_nonneg_right e4 h0.le
  have f5 := mul_le_mul_of_nonneg_right e5 h0.le
  rw [add_mul] at f3
  exact ⟨by linarith, f2, f3, by linarith, by linarith⟩

theorem blockStrike_mono (h : IsStrikeCurve c K y Θ) (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    Monotone (blockStrike K a r) := fun i j hij => by
  have hp : ∀ x : ℝ, max x (a / 2) ∈ Ioi (0 : ℝ) := fun x =>
    lt_of_lt_of_le (half_pos ha) (le_max_right _ _)
  refine h.monotoneOn (hp _) (hp _) (max_le_max ?_ le_rfl)
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  gcongr

theorem blockStrike_eq {r : ℝ} {n : ℕ} (hn : a / 2 ≤ n * r) : blockStrike K a r n = K (n * r) := by
  rw [blockStrike, max_eq_left hn]

theorem blockStrike_pos (h : IsStrikeCurve c K y Θ) (ha : 0 < a) (r : ℝ) (n : ℕ) :
    0 < blockStrike K a r n :=
  h.strike_pos (lt_of_lt_of_le (by positivity) (le_max_right _ _))

theorem block_exp_floor_le {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.exp (⌊Real.log x / δ⌋ * δ) ≤ x := by
  have := Int.floor_le (Real.log x / δ)
  rw [le_div_iff₀ hδ] at this
  exact (Real.exp_le_exp.2 this).trans (Real.exp_log hx).le

/-- The excursion weights satisfy every condition of `WalkInput`. -/
theorem block_walkInput (h : IsStrikeCurve c K y Θ) (ha : 0 < a)
    (hB : BlockBounds K y Θ a b R S F η m ω ρ) (hM : IsFineMesh Θ a b S η m ρ ϖ δ L)
    (hn₀ : a / 2 ≤ n₀ * (ϖ * δ ^ 2)) (hN : N * (ϖ * δ ^ 2) ≤ b) (hN0 : 0 < N) :
    WalkInput ϖ δ N (blockStrike K a (ϖ * δ ^ 2)) (blockLow K y a δ (ϖ * δ ^ 2) n₀ L N)
      (blockWeight K Θ ϖ δ η R n₀ L N) (IsBlockEnd n₀ L N) ⌊R / δ⌋ := by
  classical
  have hδ := hM.mesh_pos
  have hϖ := hM.laziness_pos
  have hη := hB.η_pos
  have hη1 := hB.η_le
  have h0 : 0 < ϖ * δ ^ 2 := by positivity
  have hq0 := latticeLaw_nonneg (ϖ := ϖ) (δ := δ) hϖ (by linarith [hM.laziness_le])
  have hp0 : ϖ ≤ upProb ϖ δ + downProb ϖ δ :=
    le_upProb_add_downProb hϖ.le (by linarith [hM.laziness_le])
  have hpos : ∀ n, n₀ ≤ n → n < N → 0 < blockTime (ϖ * δ ^ 2) n₀ L n := fun n h1 h2 =>
    lt_of_lt_of_le (by positivity) (block_times hB hM hn₀ hN h1 h2).1
  have hact : ∀ n, n₀ ≤ n → n < N → a / 2 ≤ n * (ϖ * δ ^ 2) := fun n h1 h2 =>
    (block_times hB hM hn₀ hN h1 h2).1.trans (block_times hB hM hn₀ hN h1 h2).2.1
  refine ⟨hϖ, hδ, upProb_add_downProb_le_half hϖ hM.laziness_le hδ.le hM.mesh_le_one,
    blockStrike_mono h ha h0.le, ?_, ?_, ?_, ?_, ?_, hN0, Or.inr (Or.inl (by omega))⟩
  · intro n
    unfold blockLow
    split_ifs with hn
    · obtain ⟨e1, e2, -⟩ := block_times hB hM hn₀ hN hn.1 hn.2
      have hv := hpos n hn.1 hn.2
      rw [blockStrike_eq (e1.trans e2)]
      exact (block_exp_floor_le (h.y_pos _ hv) hδ).trans
        ((h.y_lt _ hv).le.trans (h.monotoneOn hv (hv.trans_le e2) e2))
    · exact block_exp_floor_le (blockStrike_pos h ha _ _) hδ
  · intro n x
    unfold blockWeight
    split_ifs with hn
    · have hv := hpos n hn.1 hn.2.1
      have := h.rate_pos _ hv
      have := block_logDensity_pos hv (x * δ)
      have : 0 ≤ 1 - 4 * η := by linarith
      positivity
    · exact le_rfl
  · intro n x hx
    unfold blockWeight at hx
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hx
    obtain ⟨e1, e2, e3, -, -⟩ := block_times hB hM hn₀ hN h1 h2
    have hv := hpos n h1 h2
    have hv' : 0 < blockTime (ϖ * δ ^ 2) n₀ L n + L * (ϖ * δ ^ 2) := by positivity
    have e4 : a / 2 ≤ ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) := (hact n h1 h2).trans (by
      push_cast; nlinarith)
    refine ⟨?_, h4, ?_⟩
    · rw [blockLow, ite_eq_left ⟨h1, h2⟩]
      have h5 : Real.exp (⌊Real.log (y (blockTime (ϖ * δ ^ 2) n₀ L n)) / δ⌋ * δ) <
          Real.exp (x * δ) :=
        (block_exp_floor_le (h.y_pos _ hv) hδ).trans_lt ((h.y_lt _ hv).trans_le
          ((h.monotoneOn hv hv' (by linarith [mul_nonneg L.cast_nonneg (α := ℝ) h0.le])).trans h3))
      have h6 := lt_of_mul_lt_mul_right (Real.exp_lt_exp.1 h5) hδ.le
      exact_mod_cast h6
    · rw [blockStrike_eq e4]
      exact (h.monotoneOn (lt_of_lt_of_le (by positivity) e4) hv' e3).trans h3
  · intro n hn
    simp only [IsBlockEnd, not_or, not_lt, not_le] at hn
    obtain ⟨h1, h2, h3⟩ := hn
    have e : blockTime (ϖ * δ ^ 2) n₀ L (n + 1) = blockTime (ϖ * δ ^ 2) n₀ L n := by
      unfold blockTime; rw [blockStart_succ h1 h3]
    have c1 : n₀ ≤ n + 1 := by omega
    have c2 : n < N := by omega
    refine ⟨?_, ?_⟩
    · simp only [blockLow, h1, h2, c1, c2, e, and_self, ite_true]
    · funext x
      simp only [blockWeight, h1, h2, c1, c2, e, true_and]
  · intro n i hi
    have hpi : 0 ≤ (upProb ϖ δ + downProb ϖ δ) * latticeLaw ϖ δ n i :=
      mul_nonneg (hϖ.le.trans hp0) (hq0 n i)
    by_cases hn : n₀ ≤ n ∧ n < N
    swap
    · have hz : ∑ x ∈ Finset.Icc i ⌊R / δ⌋, blockWeight K Θ ϖ δ η R n₀ L N n x = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [blockWeight, ite_eq_right]; exact fun hh => hn ⟨hh.1, hh.2.1⟩
      rw [hz, mul_zero]; exact hpi
    obtain ⟨h1, h2⟩ := hn
    obtain ⟨e1, e2, e3, e4, e5⟩ := block_times hB hM hn₀ hN h1 h2
    have hv := hpos n h1 h2
    have hLh : 0 ≤ (L : ℝ) * (ϖ * δ ^ 2) := by positivity
    have e6 : (n : ℝ) * (ϖ * δ ^ 2) ≤ ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) := by push_cast; nlinarith
    have m1 : blockTime (ϖ * δ ^ 2) n₀ L n ∈ Icc (a / 2) (b + 1) := ⟨e1, by linarith⟩
    have m2 : (n : ℝ) * (ϖ * δ ^ 2) ∈ Icc (a / 2) (b + 1) := ⟨e1.trans e2, by linarith⟩
    have hLρ := hM.length_le
    have hρ := hB.ρ_pos
    have hsum : ∑ x ∈ Finset.Icc i ⌊R / δ⌋, blockWeight K Θ ϖ δ η R n₀ L N n x =
        ∑ x ∈ Finset.Icc i ⌊R / δ⌋,
          (if K (blockTime (ϖ * δ ^ 2) n₀ L n + L * (ϖ * δ ^ 2)) ≤ Real.exp (x * δ) then
            (1 - 4 * η) * ϖ * δ ^ 2 * Θ (blockTime (ϖ * δ ^ 2) n₀ L n) *
              logDensity (blockTime (ϖ * δ ^ 2) n₀ L n) (x * δ) else 0) :=
      Finset.sum_congr rfl fun x hx => by
        simp only [blockWeight, h1, h2, (Finset.mem_Icc.1 hx).2, true_and, and_true]
    rw [hsum]
    simp only [blockLow, h1, h2, and_self, ite_true] at hi ⊢
    refine block_budget_step (S := S) (ω := ω) (m := m) (v := n * (ϖ * δ ^ 2)) hδ hM.mesh_le_one hϖ
      hp0 hη (by linarith) hB.m_pos hv hB.ω_nonneg (h.y_pos _ hv) (h.y_lt _ hv) (h.rate_pos _ hv)
      (h.monotoneOn hv (show (0 : ℝ) < _ by linarith) (by linarith)) (hB.log_low _ m1) ?_
      hB.S_nonneg
      (h.budget _ hv) ?_ ?_ (hB.le_density _ m1) ?_ (hq0 n) ?_ i hi
    · have := Int.floor_le (R / δ)
      rw [le_div_iff₀ hδ] at this
      exact this.trans hB.R_le
    · intro u u' hu huu
      exact hB.density_osc _ m1 _ m1 (by rw [sub_self, abs_zero]; linarith) u u' hu
        (huu.trans hM.mesh_le_length)
    · intro u hu
      refine (hB.density_osc _ m1 _ m2 ?_ u u hu (by rw [sub_self, abs_zero]; exact hρ.le)).trans
        (by linarith [hB.ω_le])
      rw [abs_le]; constructor <;> linarith
    · have := hB.rate_mul _ m1
      have := hM.rate_mul _ m1
      linarith
    · intro j hj
      have := (abs_le.1 (hM.local_limit n m2.1 m2.2 j hj)).1
      linarith

/-- **The error of one step.** The excursions pay for the rise of the strike up to a small part of
it. At the end of a block the whole rise and the stopped excursions are charged. -/
theorem block_walkError (h : IsStrikeCurve c K y Θ) (ha : 0 < a)
    (hB : BlockBounds K y Θ a b R S F η m ω ρ) (hM : IsFineMesh Θ a b S η m ρ ϖ δ L)
    (hn₀ : a / 2 ≤ n₀ * (ϖ * δ ^ 2)) (hN : N * (ϖ * δ ^ 2) ≤ b) {D : ℝ}
    (hD : ∀ v ∈ Icc (a / 2) (b + 1), Θ v * (K v - y v) / 2 ≤ D) {n : ℕ} (h1 : n₀ ≤ n) (h2 : n < N)
    [Decidable (IsBlockEnd n₀ L N n)] :
    walkError ϖ δ (blockStrike K a (ϖ * δ ^ 2)) (blockLow K y a δ (ϖ * δ ^ 2) n₀ L N)
        (blockWeight K Θ ϖ δ η R n₀ L N) (IsBlockEnd n₀ L N) n ≤
      (8 * η + 2 * (F + 1) * η + Real.exp (-R) + 2 * ϖ) *
          (blockStrike K a (ϖ * δ ^ 2) (n + 1) - blockStrike K a (ϖ * δ ^ 2) n) +
        if IsBlockEnd n₀ L N n then (D + 2 * K b) * ϖ else 0 := by
  classical
  have hδ := hM.mesh_pos
  have hϖ := hM.laziness_pos
  have hη := hB.η_pos
  have hη1 := hB.η_le
  have hF0 := hB.F_nonneg
  have h0 : 0 < ϖ * δ ^ 2 := by positivity
  have h01 : ϖ * δ ^ 2 ≤ ϖ := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hM.mesh_le_one
    nlinarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := block_times hB hM hn₀ hN h1 h2
  have hv : 0 < blockTime (ϖ * δ ^ 2) n₀ L n := lt_of_lt_of_le (by positivity) e1
  have hLh : 0 ≤ (L : ℝ) * (ϖ * δ ^ 2) := by positivity
  have hLρ := hM.length_le
  have hρ := hB.ρ_pos
  have hstep := hM.step_le
  have hsucc : ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) = n * (ϖ * δ ^ 2) + ϖ * δ ^ 2 := by push_cast; ring
  have hmono := blockStrike_mono (K := K) h ha h0.le
  have hΔ : 0 ≤ blockStrike K a (ϖ * δ ^ 2) (n + 1) - blockStrike K a (ϖ * δ ^ 2) n :=
    sub_nonneg.2 (hmono n.le_succ)
  have hq0 := latticeLaw_nonneg (ϖ := ϖ) (δ := δ) hϖ (by linarith [hM.laziness_le])
  have hp := block_move_le hϖ hδ.le hM.mesh_le_one
  have hp0 : 0 ≤ upProb ϖ δ + downProb ϖ δ := (add_pos (upProb_pos hϖ) (downProb_pos hϖ)).le
  have hk0 : blockStrike K a (ϖ * δ ^ 2) n = K (n * (ϖ * δ ^ 2)) := blockStrike_eq (e1.trans e2)
  have hk1 : blockStrike K a (ϖ * δ ^ 2) (n + 1) = K ((n + 1 : ℕ) * (ϖ * δ ^ 2)) :=
    blockStrike_eq (by rw [hsucc]; linarith)
  set v' := blockTime (ϖ * δ ^ 2) n₀ L n with hv'def
  set v₀ := (n : ℝ) * (ϖ * δ ^ 2) with hv₀def
  set v₁ := ((n + 1 : ℕ) : ℝ) * (ϖ * δ ^ 2) with hv₁def
  have hv₀ : 0 < v₀ := hv.trans_le e2
  have hv₁ : 0 < v₁ := by rw [hsucc]; linarith
  have hb0 : 0 < b := hv₁.trans_le e4
  have hq1 : ∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), latticeLaw ϖ δ (n + 1) i = 1 := by
    have := sum_latticeLaw hϖ.le δ (n + 1); push_cast at this; exact this
  have hq2 : ∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1),
      Real.exp (i * δ) * latticeLaw ϖ δ (n + 1) i = 1 := by
    have := sum_latticeLaw_mul_exp hϖ.le δ (n + 1); push_cast at this
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  -- the rise of the strike in this step, by the mean value theorem
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope K (fun v => Θ v * (K v - y v) / 2)
    (show v₀ < v₁ by rw [hsucc]; linarith)
    (h.continuousOn_strike.mono fun v hv => hv₀.trans_le hv.1)
    fun v hv => h.hasDerivAt v (hv₀.trans hv.1)
  have hrise : K v₁ - K v₀ = Θ z * (K z - y z) / 2 * (ϖ * δ ^ 2) := by
    rw [hz', show v₁ - v₀ = ϖ * δ ^ 2 by rw [hsucc]; ring]; field_simp
  have mz : z ∈ Icc (a / 2) (b + 1) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have m' : v' ∈ Icc (a / 2) (b + 1) := ⟨e1, by linarith⟩
  have m₀ : v₀ ∈ Icc (a / 2) (b + 1) := ⟨by linarith, by linarith⟩
  have m₁ : v₁ ∈ Icc (a / 2) (b + 1) := ⟨by linarith, by linarith⟩
  have hKb : K v₁ ≤ K b := h.monotoneOn hv₁ hb0 e4
  have hK1 : 0 < K v₁ := h.strike_pos hv₁
  rw [hk0, hk1] at hΔ
  have hmove : (upProb ϖ δ + downProb ϖ δ) * (K v₁ - K v₀) ≤ 2 * ϖ * (K v₁ - K v₀) := by gcongr
  unfold walkError
  rw [hk0, hk1]
  by_cases hlast : IsBlockEnd n₀ L N n
  · simp only [hlast, ite_true, sub_zero]
    have hs : (∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), if K v₀ < Real.exp (i * δ) then
        max (latticeLaw ϖ δ (n + 1) i * (K v₁ - K v₀)) 0 else 0) ≤ K v₁ - K v₀ := by
      calc _ ≤ ∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1),
            latticeLaw ϖ δ (n + 1) i * (K v₁ - K v₀) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have := mul_nonneg (hq0 (n + 1) i) hΔ
            split_ifs
            · exact max_le le_rfl this
            · exact this
        _ = _ := by rw [← Finset.sum_mul, hq1, one_mul]
    have h3 : K v₁ - K v₀ ≤ D * ϖ := by
      have hD0 := hD z mz
      have hz0 : 0 ≤ Θ z * (K z - y z) / 2 := by
        have hz1 := hv₀.trans hz.1
        have := sub_pos.2 (h.y_lt z hz1)
        have := h.rate_pos z hz1
        positivity
      rw [hrise]
      exact mul_le_mul hD0 h01 h0.le (hz0.trans hD0)
    have h4 : (upProb ϖ δ + downProb ϖ δ) * K v₁ ≤ 2 * ϖ * K b := by gcongr
    have h5 : 0 ≤ (8 * η + 2 * (F + 1) * η + Real.exp (-R)) * (K v₁ - K v₀) := by positivity
    linarith
  · simp only [hlast, ite_false, add_zero]
    simp only [IsBlockEnd, not_or, not_lt, not_le] at hlast
    have hκpos : 0 < v' + L * (ϖ * δ ^ 2) := by positivity
    have mκ : v' + L * (ϖ * δ ^ 2) ∈ Icc (a / 2) (b + 1) := ⟨by linarith, e5⟩
    have hmain := block_error_step (δ := δ) (ϖ := ϖ) (η := η) (m := m) (S := S) (y' := y v')
      (K' := K v') (r' := Θ v') (κ := K (v' + L * (ϖ * δ ^ 2))) (v' := v') (v := v₁)
      (zl := Real.exp (⌊Real.log (y v') / δ⌋ * δ)) (k₀ := K v₀) (k₁ := K v₁) (F := F) (R := R)
      (q := latticeLaw ϖ δ (n + 1)) (Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1))
      hδ hM.mesh_le hϖ hη1 hv (h.y_lt _ hv) (h.rate_pos _ hv) (block_exp_floor_le (h.y_pos _ hv) hδ)
      (by linarith) (h.monotoneOn hv hv₀ e2) (h.strike_pos hv) (h.monotoneOn hv₁ hκpos e3) hB.R_le
      (hB.log_strike _ mκ) ?_ ?_ ?_ ?_ (hB.le_density _ m') (hB.density_le _ m₁) hF0 hB.m_le
      hM.tanh_ge (hq0 (n + 1)) ?_ hq1.le hq2.le
    · have hcongr : ∀ i : ℤ, blockWeight K Θ ϖ δ η R n₀ L N n i =
          if K (v' + L * (ϖ * δ ^ 2)) ≤ Real.exp (i * δ) ∧ i ≤ ⌊R / δ⌋ then
            (1 - 4 * η) * ϖ * δ ^ 2 * Θ v' * logDensity v' (i * δ) else 0 := fun i => by
        simp only [blockWeight, h1, h2, true_and, ← hv'def]
      have hlow : blockLow K y a δ (ϖ * δ ^ 2) n₀ L N n = ⌊Real.log (y v') / δ⌋ := by
        simp only [blockLow, h1, h2, and_self, ite_true, ← hv'def]
      simp only [hcongr, hlow]
      linarith
    · exact (hB.log_low _ m₀).trans (Real.log_le_log (h.y_pos _ hv₀) (h.y_lt _ hv₀).le)
    · refine hB.log_osc _ mκ _ m₀ ?_
      rw [abs_le]; constructor <;> linarith
    · rw [hrise]
      have := hB.slope_osc _ mz _ m' (by
        rw [abs_le]; constructor <;> linarith [hz.1, hz.2])
      calc _ ≤ (1 + η) * (Θ v' * (K v' - y v') / 2) * (ϖ * δ ^ 2) := by gcongr
        _ = _ := by ring
    · intro u hu
      refine (hB.density_osc _ m₁ _ m' ?_ u u hu (by rw [sub_self, abs_zero]; exact hρ.le)).trans
        (by linarith [hB.ω_le])
      rw [abs_le]; constructor <;> linarith
    · intro i hi
      have := (abs_le.1 (hM.local_limit (n + 1) m₁.1 m₁.2 i hi)).2
      linarith

end

/-- `tanh x` is close to `x` near zero, so the gain of an excursion has the expected size. -/
theorem block_tanh_ge {η : ℝ} (hη : 0 < η) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (1 - η) * (δ / 2) ≤ Real.tanh (δ / 2) := by
  have h1 : Tendsto (fun δ : ℝ => 1 - (1 - η) * Real.cosh (δ / 2)) (𝓝[>] 0) (𝓝 η) := by
    have : ContinuousAt (fun δ : ℝ => 1 - (1 - η) * Real.cosh (δ / 2)) 0 := by fun_prop
    have h2 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h2
  filter_upwards [h1.eventually (lt_mem_nhds hη), self_mem_nhdsWithin] with δ h2 h3
  have h4 : 0 < δ / 2 := half_pos h3
  have h5 : δ / 2 ≤ Real.sinh (δ / 2) := Real.self_le_sinh_iff.2 h4.le
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
  nlinarith

/-- **The input of the walk.** For a strike curve, variance times `0 < a < b` and `ε > 0` there is a
laziness `ϖ` such that for every small mesh `δ` some excursion data satisfy `WalkInput`, and the
total error over the steps from time `a` to time `b` is at most `ε`. -/
theorem exists_walkInput {c : ℝ} {K y Θ : ℝ → ℝ} (h : IsStrikeCurve c K y Θ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ϖ, 0 < ϖ ∧ ϖ < 1 ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∃ (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (R : ℤ),
        WalkInput ϖ δ ⌊b / (ϖ * δ ^ 2)⌋₊ (fun n => K (max (n * (ϖ * δ ^ 2)) (a / 2))) ℓ g last R ∧
        ∑ n ∈ Finset.Ico ⌊a / (ϖ * δ ^ 2)⌋₊ ⌊b / (ϖ * δ ^ 2)⌋₊,
          walkError ϖ δ (fun n => K (max (n * (ϖ * δ ^ 2)) (a / 2))) ℓ g last n ≤ ε := by
  classical
  have hb : 0 < b := ha.trans hab
  have hKb : 0 < K b := h.strike_pos hb
  -- bounds of the slope and of the rate on the compact set of times
  have hI0 : Icc (a / 2) (b + 1) ⊆ Ioi 0 := fun v hv =>
    lt_of_lt_of_le (by positivity : (0 : ℝ) < a / 2) hv.1
  have hΘc := h.continuousOn_rate.mono hI0
  obtain ⟨D₀, hD₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hΘc.mul ((h.continuousOn_strike.mono hI0).sub (h.continuousOn_y.mono hI0))).div_const 2)
  obtain ⟨Θ₀, hΘ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hΘc
  set D := max D₀ 0
  have hD : ∀ v ∈ Icc (a / 2) (b + 1), Θ v * (K v - y v) / 2 ≤ D := fun v hv =>
    ((le_abs_self _).trans (hD₀ v hv)).trans (le_max_left _ _)
  have hD0 : 0 ≤ D := le_max_right _ _
  set Θ₁ := max Θ₀ 1
  have hΘ₁0 : 0 < Θ₁ := lt_max_of_lt_right one_pos
  have hΘ₁ : ∀ v ∈ Icc (a / 2) (b + 1), Θ v ≤ Θ₁ := fun v hv =>
    ((le_abs_self _).trans (hΘ₀ v hv)).trans (le_max_left _ _)
  -- first the range of prices, then the slack, the block length and the laziness
  set ε' := ε / (4 * K b) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨S, F, hF, HB⟩ := exists_blockBounds h ha hab (-Real.log ε')
  have hexp : Real.exp (-(-Real.log ε')) = ε' := by rw [neg_neg, Real.exp_log hε'0]
  set R := -Real.log ε'
  set η := min (1 / 8) (ε' / (8 + 2 * (F + 1)))
  have hη : 0 < η := by positivity
  have hη2 : 8 * η + 2 * (F + 1) * η ≤ ε' := by
    have : η ≤ ε' / (8 + 2 * (F + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨m, ω, ρ, hB⟩ := HB η hη (min_le_left _ _)
  have hρ := hB.ρ_pos
  have hm := hB.m_pos
  set B := b / ρ + 1 with hBdef
  have hB0 : 0 < B := by positivity
  set ϖ := min (1 / 4) (min (ε' / 2) (ε / (4 * (B * (D + 2 * K b)))))
  have hϖ : 0 < ϖ := by positivity
  have hϖ4 : ϖ ≤ 1 / 4 := min_le_left _ _
  have hϖ1 : 2 * ϖ ≤ ε' := by
    have : ϖ ≤ ε' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hϖ2 : B * ((D + 2 * K b) * ϖ) ≤ ε / 4 := by
    have : ϖ ≤ ε / (4 * (B * (D + 2 * K b))) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨δ₁, hδ₁, hLL⟩ := latticeLaw_local_limit hϖ (by linarith) (half_pos ha)
    (show a / 2 ≤ b + 1 by linarith) S (show 0 < η * m by positivity)
  obtain ⟨δ₂, hδ₂, hth⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (block_tanh_ge hη)
  refine ⟨ϖ, hϖ, by linarith, min (min δ₁ δ₂) (min (min 1 η) (min (min ρ (a / 2))
    (η * m / (4 * Θ₁)))), by have : (0 : ℝ) < δ₂ := hδ₂; positivity, fun δ hδ hδ' => ?_⟩
  simp only [lt_min_iff] at hδ'
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩, ⟨d5, d6⟩, d7⟩ := hδ'
  set r := ϖ * δ ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hrδ : r ≤ δ := by
    have : ϖ * δ ≤ 1 := by nlinarith
    calc r = (ϖ * δ) * δ := by rw [hr]; ring
      _ ≤ 1 * δ := by gcongr
      _ = δ := one_mul δ
  set L := ⌈ρ / r⌉₊
  have hL : 0 < L := Nat.ceil_pos.2 (by positivity)
  have hL1 : ρ ≤ L * r := by rw [← div_le_iff₀ hr0]; exact Nat.le_ceil _
  have hL2 : L * r ≤ ρ + r := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ρ / r by positivity)).le
    calc (L : ℝ) * r ≤ (ρ / r + 1) * r := by gcongr
      _ = ρ + r := by field_simp
  have hM : IsFineMesh Θ a b S η m ρ ϖ δ L := by
    refine ⟨hϖ, hϖ4, hδ, d3.le, d4.le, d5.le, hrδ.trans d5.le, hrδ.trans d6.le, ?_,
      hth ⟨hδ, d2⟩, hL, by linarith, hLL δ hδ d1⟩
    intro v hv
    rw [lt_div_iff₀ (by positivity)] at d7
    have := mul_le_mul_of_nonneg_right (hΘ₁ v hv) (show 0 ≤ 2 * δ by positivity)
    linarith
  set n₀ := ⌊a / r⌋₊
  set N := ⌊b / r⌋₊
  have hn₀ : a / 2 ≤ n₀ * r := by
    have := (Nat.lt_floor_add_one (a / r)).le
    rw [div_le_iff₀ hr0] at this
    linarith
  have hN : N * r ≤ b := by
    have := Nat.floor_le (show 0 ≤ b / r by positivity)
    rwa [le_div_iff₀ hr0] at this
  have hN0 : 0 < N := Nat.floor_pos.2 ((one_le_div hr0).2 (by linarith))
  have hnN : n₀ ≤ N := Nat.floor_mono (by gcongr)
  refine ⟨blockLow K y a δ r n₀ L N, blockWeight K Θ ϖ δ η R n₀ L N, IsBlockEnd n₀ L N, ⌊R / δ⌋,
    block_walkInput h ha hB hM hn₀ hN hN0, ?_⟩
  have hsum := Finset.sum_le_sum fun n hn =>
    block_walkError h ha hB hM hn₀ hN hD (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2
  refine hsum.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_Ico_sub (blockStrike K a r) hnN,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hexp]
  have hcard : (((Finset.Ico n₀ N).filter (IsBlockEnd n₀ L N)).card : ℝ) ≤ B := by
    refine (card_blockEnd hL).trans ?_
    rw [hBdef]
    gcongr ?_ + 1
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_le_div_iff₀ hL' hρ]
    calc (N : ℝ) * ρ ≤ N * (L * r) := by gcongr
      _ = N * r * L := by ring
      _ ≤ b * L := by gcongr
  have hrise : blockStrike K a r N - blockStrike K a r n₀ ≤ K b := by
    have h1 : blockStrike K a r N ≤ K b :=
      h.monotoneOn (lt_of_lt_of_le (half_pos ha) (le_max_right _ _)) hb (max_le hN (by linarith))
    linarith [blockStrike_pos h ha r n₀]
  have hrise0 : 0 ≤ blockStrike K a r N - blockStrike K a r n₀ :=
    sub_nonneg.2 (blockStrike_mono h ha hr0.le hnN)
  have h1 : (8 * η + 2 * (F + 1) * η + ε' + 2 * ϖ) * (blockStrike K a r N - blockStrike K a r n₀) ≤
      3 * ε' * K b := by gcongr; linarith
  have h2 : 3 * ε' * K b = 3 / 4 * ε := by rw [hε']; field_simp
  have h3 : (((Finset.Ico n₀ N).filter (IsBlockEnd n₀ L N)).card : ℝ) * ((D + 2 * K b) * ϖ) ≤
      B * ((D + 2 * K b) * ϖ) := by gcongr
  linarith

end AmericanCallFullSurfaceMinimaxFactor
