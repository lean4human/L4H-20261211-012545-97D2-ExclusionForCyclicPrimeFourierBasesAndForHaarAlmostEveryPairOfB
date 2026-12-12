import Target

open Complex Matrix MeasureTheory Filter
open scoped ComplexOrder ComplexConjugate Topology

variable {d : ℕ}

abbrev KDMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def KDRegular (U : KDMat d) : Prop := ∀ i k, U i k ≠ 0

lemma kd_factor {U A : KDMat d} (hn : KDRegular U) (h : GenKDReal 1 U A) :
    ∃ R : KDMat d, (∀ i k, conj (R i k) = R i k) ∧
      ∀ i k, (A * U) i k = R i k * U i k := by
  refine ⟨fun i k => genSymbol 1 U A i k, ?_, ?_⟩
  · intro i k
    exact Complex.conj_eq_iff_im.mpr (h i k)
  · intro i k
    simp only [genSymbol, conjTranspose_one, one_mul, div_mul_cancel₀ _ (hn i k)]

lemma kd_pair {U X L : KDMat d} (hn : KDRegular U)
    (hx : GenKDReal 1 U X) (hl : GenKDReal 1 U L) (i k : Fin d) :
    (X * U) i k * conj ((L * U) i k) = (L * U) i k * conj ((X * U) i k) := by
  obtain ⟨R, hr, e⟩ := kd_factor hn hx
  obtain ⟨S, hs, f⟩ := kd_factor hn hl
  rw [e, f, map_mul, map_mul, hr, hs]
  ring

lemma kd_comm_diags {U X L : KDMat d} (hu : U * Uᴴ = 1) (hn : KDRegular U)
    (hX : X.IsHermitian) (hx : GenKDReal 1 U X)
    (hL : L.IsHermitian) (hl : GenKDReal 1 U L) :
    (∀ i, (X * L - L * X) i i = 0) ∧
    (∀ k, (Uᴴ * (X * L - L * X) * U) k k = 0) := by
  have aux (A B : KDMat d) (hB : B.IsHermitian) :
      A * B = (A * U) * (B * U)ᴴ := by
    rw [conjTranspose_mul, hB.eq, ← Matrix.mul_assoc, Matrix.mul_assoc A U,
      hu, Matrix.mul_one]
  constructor
  · intro i
    rw [Matrix.sub_apply, sub_eq_zero, aux X L hL, aux L X hX, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => kd_pair hn hx hl i k
  · intro k
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero]
    have e (A B : KDMat d) (hA : A.IsHermitian) :
        Uᴴ * (A * B) * U = (A * U)ᴴ * (B * U) := by
      rw [conjTranspose_mul, hA.eq]
      simp only [Matrix.mul_assoc]
    rw [e X L hX, e L X hL, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [conjTranspose_apply, conjTranspose_apply, mul_comm, mul_comm _ ((X * U) i k)]
    exact kd_pair hn hl hx i k

lemma kd_sld_trace {ρ X L : KDMat d} (he : GenIsSLD ρ X L)
    (hz : (ρ * (X * L - L * X)).trace = 0) :
    (ρ * L * L).trace = 0 := by
  have h := congrArg (fun M : KDMat d => (M * L).trace) he
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, trace_smul, trace_add,
    trace_sub, smul_eq_mul] at h
  rw [← trace_mul_cycle ρ L L, ← trace_mul_cycle ρ L X] at h
  rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_sub] at hz
  rw [hz, mul_zero] at h
  linear_combination h

def KDSplit (U : KDMat d) : Prop :=
  ∀ R : KDMat d, (∀ i j, ∑ k, (R i k - R j k) * (U i k * conj (U j k)) = 0) →
    ∃ a b : Fin d → ℂ, ∀ i k, R i k = a i + b k

lemma kd_constraint {U A R : KDMat d} (hu : U * Uᴴ = 1) (hA : A.IsHermitian)
    (hr : ∀ i k, conj (R i k) = R i k) (e : ∀ i k, (A * U) i k = R i k * U i k)
    (i j : Fin d) : ∑ k, (R i k - R j k) * (U i k * conj (U j k)) = 0 := by
  have eq : (A * U) * Uᴴ = U * (A * U)ᴴ := by
    rw [conjTranspose_mul, hA.eq, Matrix.mul_assoc, hu, ← Matrix.mul_assoc, hu,
      Matrix.one_mul, Matrix.mul_one]
  calc
    _ = ((A * U) * Uᴴ) i j - (U * (A * U)ᴴ) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [conjTranspose_apply, Complex.star_def, e, map_mul, hr]
      ring
    _ = 0 := by rw [eq, sub_self]

lemma kd_exclusion {U : KDMat d} (hu : U * Uᴴ = 1) (hn : KDRegular U)
    (hs : KDSplit U) : MixedExclusion 1 U := by
  intro ρ X L hp _ hρ hX hx hL hl he
  obtain ⟨R, hr, e⟩ := kd_factor hn hρ
  obtain ⟨a, b, hab⟩ := hs R (kd_constraint hu hp.isHermitian hr e)
  have h : ρ * U = diagonal a * U + U * diagonal b := by
    ext i k
    rw [e, hab, Matrix.add_apply, diagonal_mul, mul_diagonal]
    ring
  have dec : ρ = diagonal a + U * diagonal b * Uᴴ := by
    have h' := congrArg (fun M : KDMat d => M * Uᴴ) h
    simpa only [Matrix.add_mul, Matrix.mul_assoc, hu, Matrix.mul_one] using h'
  obtain ⟨h₁, h₂⟩ := kd_comm_diags hu hn hX hx hL hl
  apply kd_sld_trace he
  let D := X * L - L * X
  change (ρ * D).trace = 0
  rw [dec, Matrix.add_mul, trace_add, Matrix.mul_assoc (U * diagonal b),
    trace_mul_comm (U * diagonal b), ← Matrix.mul_assoc, trace_mul_comm _ (diagonal b)]
  simp [Matrix.trace, diagonal_mul, D, h₁, h₂]

open ZMod AddChar

open Fin.CommRing in
lemma kd_char {p : ℕ} [NeZero p] (i k : Fin p) :
    fourierMat p i k = stdAddChar (finEquiv p i * finEquiv p k) / (Real.sqrt p : ℂ) := by
  have h (j : Fin p) : finEquiv p j = (j.val : ZMod p) := by
    rw [← map_natCast (finEquiv p), Fin.cast_val_eq_self]
  have e := ZMod.stdAddChar_coe (N := p) ((i.val : ℤ) * k.val)
  push_cast at e
  rw [h, h, e]
  rfl

lemma kd_four_prod {p : ℕ} [NeZero p] (i j k : Fin p) :
    fourierMat p i k * conj (fourierMat p j k) =
    stdAddChar ((finEquiv p i - finEquiv p j) * finEquiv p k) / (p : ℂ) := by
  have hc (x : ZMod p) : conj (stdAddChar x) = stdAddChar (-x) := by
    rw [stdAddChar_apply, stdAddChar_apply, ← Circle.coe_inv_eq_conj, map_neg_eq_inv]
  have h : (Real.sqrt p : ℂ) * Real.sqrt p = p := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [kd_char, kd_char, map_div₀, hc, Complex.conj_ofReal, div_mul_div_comm, h,
    ← map_add_eq_mul, sub_mul, sub_eq_add_neg]

lemma kd_orth {p : ℕ} [NeZero p] (t : ZMod p) :
    (∑ i : ZMod p, stdAddChar (t * i)) = if t = 0 then ↑p else 0 := by
  split_ifs with h
  · simp [h, map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

lemma kd_four_unitary {p : ℕ} [NeZero p] : fourierMat p * (fourierMat p)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, kd_four_prod,
    ← Finset.sum_div, Matrix.one_apply]
  have e : (∑ k, stdAddChar ((finEquiv p i - finEquiv p j) * finEquiv p k)) =
      ∑ k, stdAddChar ((finEquiv p i - finEquiv p j) * k) :=
    (finEquiv p).toEquiv.sum_comp (fun k => stdAddChar ((finEquiv p i - finEquiv p j) * k))
  simp only [e, kd_orth, sub_eq_zero, (finEquiv p).injective.eq_iff]
  split <;> simp [NeZero.ne (p : ℂ)]

lemma kd_shift {p : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) (t : ZMod p) (ht : t ≠ 0)
    (h : ∀ x, f (x + t) = f x) (x : ZMod p) : f x = f 0 := by
  have aux (n : ℕ) : f (n * t) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih]
  simpa only [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht] using aux (x / t).val

lemma kd_dft_rows {p : ℕ} [Fact p.Prime] (R : ZMod p → ZMod p → ℂ)
    (h : ∀ x y, ∑ k, (R x k - R y k) * stdAddChar ((x - y) * k) = 0)
    (x t : ZMod p) (ht : t ≠ 0) :
    dft (R x) t = dft (R 0) t := by
  apply kd_shift (fun z => dft (R z) t) (-t) (neg_ne_zero.mpr ht)
  intro z
  rw [dft_apply, dft_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  convert h (z + -t) z using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [add_sub_cancel_left, neg_mul, mul_comm t, smul_eq_mul, smul_eq_mul]
  ring

lemma kd_row_diff {p : ℕ} [NeZero p] (f : ZMod p → ℂ)
    (h : ∀ t, t ≠ 0 → dft f t = 0) (k : ZMod p) : f k = f 0 := by
  have eq (x : ZMod p) : f x = (p : ℂ)⁻¹ • dft f 0 := by
    conv_lhs => rw [← dft.symm_apply_apply f, invDFT_apply]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun i _ hi => by rw [h i hi, smul_zero]),
      zero_mul, map_zero_eq_one, one_smul]
  exact (eq k).trans (eq 0).symm

lemma kd_four_split {p : ℕ} [Fact p.Prime] : KDSplit (fourierMat p) := by
  intro S hs
  let e := finEquiv p
  let R : ZMod p → ZMod p → ℂ := fun x y => S (e.symm x) (e.symm y)
  have h (x y : ZMod p) : ∑ k, (R x k - R y k) * stdAddChar ((x - y) * k) = 0 := by
    have h' := hs (e.symm x) (e.symm y)
    simp only [kd_four_prod, ← mul_div_assoc, ← Finset.sum_div,
      div_eq_zero_iff, NeZero.ne (p : ℂ), or_false] at h'
    rw [← e.toEquiv.sum_comp]
    simpa [R, e] using h'
  refine ⟨fun i => R (e i) 0 - R 0 0, fun k => R 0 (e k), fun i k => ?_⟩
  have he := kd_row_diff (R (e i) - R 0) (fun t ht => by
    rw [map_sub, Pi.sub_apply, kd_dft_rows R h _ t ht, sub_self]) (e k)
  rw [Pi.sub_apply, Pi.sub_apply] at he
  change S i k = (R (e i) 0 - R 0 0) + R 0 (e k)
  rw [← he, sub_add_cancel]
  simp [R]

lemma kd_prime (p : ℕ) (hp : p.Prime) : MixedExclusion 1 (fourierMat p) := by
  let : Fact p.Prime := ⟨hp⟩
  apply kd_exclusion kd_four_unitary _ kd_four_split
  intro i k
  apply div_ne_zero (Complex.exp_ne_zero _)
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'

abbrev KDPair (n : ℕ) := Fin n × Fin n

noncomputable def kdC (n : ℕ) : ℂ := (I - 1) / n

-- On arrays with zero diagonal and equal row sums this is precisely the
-- Hermiticity equation. The extra terms make the system square.
noncomputable def kdMap (U : KDMat d) : (KDPair d → ℂ) →ₗ[ℂ] (KDPair d → ℂ) where
  toFun r ij :=
    (∑ k, (r (ij.1,k) - r (ij.2,k)) * (U ij.1 k * conj (U ij.2 k))) -
    (∑ k, (r (ij.1,k) - r (ij.2,k))) * (kdC d * conj (kdC d)) -
    r (ij.1,ij.1) * conj (kdC d) + r (ij.2,ij.2) * kdC d
  map_add' := by
    intro r s
    funext ⟨i,j⟩
    simp only [Pi.add_apply, add_sub_add_comm (r _) (s _) (r _) (s _),
      add_mul, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c r
    funext ⟨i,j⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sub,
      mul_assoc, ← Finset.mul_sum]
    ring

lemma kd_split_of_inj [NeZero d] {U : KDMat d} (hu : U * Uᴴ = 1)
    (hinj : Function.Injective (kdMap U)) : KDSplit U := by
  intro R h
  let a (i : Fin d) := (∑ k, R i k) / (d : ℂ)
  let b (k : Fin d) := R k k - a k
  let r : KDPair d → ℂ := fun p => R p.1 p.2 - (a p.1 + b p.2)
  have diag (i : Fin d) : r (i,i) = 0 := by dsimp [r, b]; ring
  have diff (i j k : Fin d) : r (i,k) - r (j,k) = (R i k - R j k) - (a i - a j) := by
    dsimp [r]; ring
  have rows (i j : Fin d) : ∑ k, (r (i,k) - r (j,k)) = 0 := by
    simp only [diff, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, a]
    rw [mul_div_cancel₀ _ (NeZero.ne (d : ℂ)), mul_div_cancel₀ _ (NeZero.ne (d : ℂ))]
    ring
  have hh (i j : Fin d) : ∑ k, (r (i,k) - r (j,k)) * (U i k * conj (U j k)) = 0 := by
    have orth : ∑ k, U i k * conj (U j k) = if i = j then 1 else 0 := by
      simpa only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Matrix.one_apply]
        using congrArg (fun M : KDMat d => M i j) hu
    simp only [diff, sub_mul (R i _ - R j _), Finset.sum_sub_distrib, h,
      ← Finset.mul_sum, orth]
    by_cases he : i = j <;> simp [he]
  have ker : kdMap U r = 0 := by
    funext ⟨i,j⟩
    simp only [kdMap, LinearMap.coe_mk, AddHom.coe_mk, hh, rows, diag, zero_mul,
      sub_zero, add_zero, Pi.zero_apply]
  have z : r = 0 := hinj (ker.trans (map_zero _).symm)
  exact ⟨a, b, fun i k => sub_eq_zero.mp (congrFun z (i,k))⟩

noncomputable def kdW (n : ℕ) : KDMat n :=
  fun i k => (if i = k then 1 else 0) + kdC n

lemma kd_wsum (i j : Fin d) (v : Fin d → ℂ) :
    ∑ k, v k * (kdW d i k * conj (kdW d j k)) =
      (if i = j then v i else 0) + v i * conj (kdC d) + v j * kdC d +
      (∑ k, v k) * (kdC d * conj (kdC d)) := by
  have e (k : Fin d) :
      v k * (kdW d i k * conj (kdW d j k)) =
      (if i = k then (if i = j then v k else 0) else 0) +
      (if i = k then v k * conj (kdC d) else 0) +
      (if j = k then v k * kdC d else 0) + v k * (kdC d * conj (kdC d)) := by
    by_cases hi : i = k <;> by_cases hj : j = k
    · simp [kdW, hi, hj]; ring
    · subst i
      simp [kdW, hj, Ne.symm hj]; ring
    · simp [kdW, hi, hj]; ring
    · simp [kdW, hi, hj]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_mul]

lemma kd_wc [NeZero d] :
    conj (kdC d) + kdC d + (d : ℂ) * (kdC d * conj (kdC d)) = 0 := by
  simp only [kdC, map_div₀, map_sub, conj_I, map_one, conj_natCast]
  have hd := NeZero.ne (d : ℂ)
  field_simp
  ring_nf
  simp [I_sq]

lemma kd_wunit [NeZero d] : kdW d * (kdW d)ᴴ = 1 := by
  ext i j
  have h := kd_wsum i j (fun _ => 1)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Matrix.one_apply, h]
  linear_combination kd_wc (d := d)

lemma kd_wreg [NeZero d] : KDRegular (kdW d) := by
  intro i k he
  have h := congrArg Complex.im he
  have hd := NeZero.ne (d : ℝ)
  by_cases hi : i = k <;> simp [kdW, hi, kdC, Complex.div_im, hd] at h

lemma kd_wapply (r : KDPair d → ℂ) (i j : Fin d) :
    kdMap (kdW d) r (i,j) = r (i,j) * kdC d - r (j,i) * conj (kdC d) := by
  have h := kd_wsum i j (fun k => r (i,k) - r (j,k))
  have e : (if i = j then r (i,i) - r (j,i) else 0) = 0 := by
    split <;> simp_all
  rw [e] at h
  simp only [kdMap, LinearMap.coe_mk, AddHom.coe_mk, h]
  ring

lemma kd_winj [NeZero d] : Function.Injective (kdMap (kdW d)) := by
  have hc : kdC d ≠ 0 := div_ne_zero (by
    intro he
    have him := congrArg Complex.im he
    simp at him) (NeZero.ne _)
  have hc' : conj (kdC d) = I * kdC d := by
    simp only [kdC, map_div₀, map_sub, conj_I, map_one, conj_natCast, ← mul_div_assoc,
      mul_sub, I_mul_I, mul_one]
    ring
  intro r s eq
  have h (i j : Fin d) : (r - s) (i,j) = (r - s) (j,i) * I := by
    apply mul_right_cancel₀ hc
    have h' := congrFun (show kdMap (kdW d) (r - s) = 0 by rw [map_sub, eq, sub_self]) (i,j)
    rw [kd_wapply, Pi.zero_apply, sub_eq_zero, hc', ← mul_assoc] at h'
    exact h'
  apply sub_eq_zero.mp
  funext ⟨i,j⟩
  have hh := h i j
  rw [h j i, mul_assoc, I_mul_I, mul_neg_one] at hh
  change (r - s) (i,j) = 0
  linear_combination hh / 2

noncomputable def kdDet (U : KDMat d) : ℂ :=
  (LinearMap.toMatrix' (kdMap U)).det

lemma kd_det_iff (U : KDMat d) : kdDet U ≠ 0 ↔ Function.Injective (kdMap U) := by
  rw [kdDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  simp only [Function.Injective, LinearMap.toMatrix'_mulVec]

noncomputable def kdTest (U : KDMat d) : ℂ :=
  kdDet U * ∏ i, ∏ k, U i k

lemma kd_test_iff (U : KDMat d) :
    kdTest U ≠ 0 ↔ Function.Injective (kdMap U) ∧ KDRegular U := by
  simp only [kdTest, mul_ne_zero_iff, kd_det_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, forall_true_left, KDRegular]

lemma kd_test_cont : Continuous (fun U : KDMat d => kdTest U) := by
  simp only [kdTest, kdDet, Matrix.det_apply', LinearMap.toMatrix'_apply,
    kdMap, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

lemma kd_analytic_conj {f : ℝ → ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t) :
    AnalyticAt ℝ (fun s => conj (f s)) t :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp hf

lemma kd_test_analytic (U : ℝ → KDMat d) (t : ℝ)
    (h : ∀ i j, AnalyticAt ℝ (fun s => U s i j) t) :
    AnalyticAt ℝ (fun s => kdTest (U s)) t := by
  simp only [kdTest, kdDet, Matrix.det_apply', LinearMap.toMatrix'_apply,
    kdMap, LinearMap.coe_mk, AddHom.coe_mk]
  apply AnalyticAt.fun_mul
  · apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.fun_mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro p _
    apply AnalyticAt.fun_add _ analyticAt_const
    apply AnalyticAt.fun_sub _ analyticAt_const
    apply AnalyticAt.fun_sub _ analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro k _
    exact analyticAt_const.fun_mul ((h _ _).fun_mul (kd_analytic_conj (h _ _)))
  · exact Finset.analyticAt_fun_prod _ fun i _ =>
      Finset.analyticAt_fun_prod _ fun j _ => h i j

abbrev KDGroup (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

open scoped Matrix.Norms.L2Operator

-- Every function on the spectrum is continuous since it is finite.
open Unitary selfAdjoint in
lemma kd_log (u : unitary (KDMat d)) :
    expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have : ContinuousOn Complex.arg (spectrum ℂ (u : KDMat d)) :=
    (u : KDMat d).finite_spectrum.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : KDMat d)]
  congr! 1 with y hy
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hy
  have eq : I * y.arg = Complex.log y :=
    Complex.ext (by simp [log_re, hy₁]) (by simp [log_im])
  have ne : y ≠ 0 := by intro h; simp [h] at hy₁
  simpa [← exp_eq_exp_ℂ, eq] using Complex.exp_log ne

open Unitary selfAdjoint in
lemma kd_path (V : KDGroup d) :
    ∃ g : ℝ → KDGroup d, g 0 = 1 ∧ g 1 = V ∧
      ∀ (U : KDGroup d) (i j : Fin d) (t : ℝ),
        AnalyticAt ℝ (fun s => ((g s * U : KDGroup d) : KDMat d) i j) t := by
  let A := argSelfAdjoint (V : unitary (KDMat d))
  refine ⟨fun s => expUnitary (s • A), ?_, ?_, ?_⟩
  · simp
  · simp only [one_smul]; exact kd_log V
  intro U i j t
  have b : AnalyticAt ℝ (fun s : ℝ => I • (s • (A : KDMat d))) t := by
    simp_rw [smul_comm I ( _ : ℝ)]
    exact analyticAt_id.smul analyticAt_const
  have c : AnalyticAt ℝ (fun s : ℝ =>
      NormedSpace.exp (I • (s • (A : KDMat d))) * (U : KDMat d)) t :=
    ((NormedSpace.exp_analytic _).comp b).mul analyticAt_const
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact (L.analyticAt _).comp c

-- A test that succeeds anywhere on an analytic curve succeeds along
-- every sufficiently small nonzero parameter.
lemma kd_punctured {f : ℝ → ℂ} (ha : AnalyticOnNhd ℝ f Set.univ)
    (hx : ∃ x, f x ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ≠ 0 := by
  rcases (ha 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨x,hx⟩ := hx
    have eq : Set.EqOn f (fun _ => 0) Set.univ :=
      ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        isPreconnected_univ (Set.mem_univ _) h
    exact (hx (eq (Set.mem_univ x))).elim
  · exact h

lemma kd_measure_eventual {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (S T : Set G) (g : ℝ → G)
    (h : ∀ x ∈ T, ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t * x ∈ S) :
    μ T ≤ μ S := by
  let a (n : ℕ) := g (1 / ((n : ℝ) + 1))
  let B (n : ℕ) : Set G := {x | ∀ m ≥ n, a m * x ∈ S}
  have mono : Monotone B := fun _ _ hle _ hx m hm => hx m (hle.trans hm)
  have incl : T ⊆ ⋃ n, B n := by
    intro x hx
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      exact ne_of_gt (by positivity)
    exact Set.mem_iUnion.mpr (eventually_atTop.1 (ht.eventually (h x hx)))
  refine (measure_mono incl).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le fun n => (measure_mono
    (show B n ⊆ (fun x => a n * x) ⁻¹' S from fun x hx => hx n le_rfl)).trans_eq
      (measure_preimage_mul μ (a n) S)

-- Left invariance bounds the measure of a union with any translate.
-- Thus every translate adds only a null set. Countably many cover the group.
lemma kd_ae_of_translate {G : Type*} [Group G] [TopologicalSpace G] [LindelofSpace G]
    [ContinuousMul G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (S : Set G) (ho : IsOpen S)
    (hne : S.Nonempty)
    (h : ∀ V : G, μ (S ∪ (fun U => V * U) ⁻¹' S) ≤ μ S) : ∀ᵐ U ∂μ, U ∈ S := by
  let T (V : G) := (fun U => V * U) ⁻¹' S
  have he (V : G) : ∀ᵐ U ∂μ, U ∈ T V → U ∈ S := by
    rw [ae_iff]
    apply measure_mono_null (t := (S ∪ T V) \ S)
    · intro U hU
      change ¬ (U ∈ T V → U ∈ S) at hU
      push Not at hU
      exact ⟨Or.inr hU.1, hU.2⟩
    · rw [measure_sdiff Set.subset_union_left ho.measurableSet.nullMeasurableSet
        (measure_ne_top μ S), tsub_eq_zero_iff_le]
      exact h V
  have cov : Set.univ ⊆ ⋃ V, T V := by
    obtain ⟨W, hW⟩ := hne
    intro U _
    refine Set.mem_iUnion.mpr ⟨W * U⁻¹, ?_⟩
    change W * U⁻¹ * U ∈ S
    simpa using hW
  obtain ⟨D,hD,hcov⟩ := isLindelof_univ.elim_countable_subcover T
    (fun V => ho.preimage (continuous_const.mul continuous_id)) cov
  have hall : ∀ᵐ U ∂μ, ∀ V ∈ D, U ∈ T V → U ∈ S :=
    (ae_ball_iff hD).mpr fun V _ => he V
  filter_upwards [hall] with U hU
  obtain ⟨V,hV,hu⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ U))
  exact hU V hV hu

lemma kd_good_ae [NeZero d] (μ : Measure (KDGroup d))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    ∀ᵐ (U : KDGroup d) ∂μ, kdTest (U : KDMat d) ≠ 0 := by
  let S : Set (KDGroup d) := {U : KDGroup d | kdTest (U : KDMat d) ≠ 0}
  have ho : IsOpen S :=
    isOpen_ne_fun (kd_test_cont.comp (show Continuous (fun U : KDGroup d => (U : KDMat d))
      from continuous_subtype_val)) continuous_const
  have hw : S.Nonempty := by
    have h : kdW d ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr kd_wunit
    exact ⟨⟨kdW d,h⟩, (kd_test_iff _).mpr ⟨kd_winj, kd_wreg⟩⟩
  apply kd_ae_of_translate μ S ho hw
  intro V
  obtain ⟨g,h₀,h₁,ha⟩ := kd_path V
  apply kd_measure_eventual μ _ _ g
  intro U hU
  let f (t : ℝ) := kdTest ((g t * U : KDGroup d) : KDMat d)
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    intro t _
    exact kd_test_analytic (fun s => ((g s * U : KDGroup d) : KDMat d)) t
      (fun i j => ha U i j t)
  apply kd_punctured hf
  rcases hU with h|h
  · refine ⟨0, ?_⟩
    simpa only [f, h₀, one_mul] using (show kdTest (U : KDMat d) ≠ 0 from h)
  · refine ⟨1, ?_⟩
    simpa only [f, h₁] using (show kdTest ((V * U : KDGroup d) : KDMat d) ≠ 0 from h)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨kd_prime, ?_⟩
  intro d μ hfin hinv
  by_cases hd : d = 0
  · subst d
    filter_upwards with U
    intro ρ X L _ _ _ _ _ _ _ _
    simp [Matrix.trace]
  · let : NeZero d := ⟨hd⟩
    filter_upwards [kd_good_ae μ] with U hU
    obtain ⟨hi,hn⟩ := (kd_test_iff _).mp hU
    have hu : (U : KDMat d) * (U : KDMat d)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.property
    exact kd_exclusion hu hn (kd_split_of_inj hu hi)
