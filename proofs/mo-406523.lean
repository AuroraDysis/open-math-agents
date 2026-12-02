import OMAStatements.S_mo_406523

/-!
# A smooth counterexample to the proposed dust FLRW decay estimate

The spatial quadratic has constant Laplacian. The compensating time term
forces a spatially constant velocity whose ratio to the proposed bound grows
linearly in physical time.
-/

open MeasureTheory OMA.S_mo_406523

namespace FLRWDust

private noncomputable def field (z : ℝ × Space) : ℝ :=
  9 * z.1 ^ (2/3 : ℝ) + 5 * (z.2 0)^2

private theorem velocity (t : ℝ) (x : Space) :
    dt field t x = 6 * t ^ (-1/3 : ℝ) := by
  change deriv (fun s : ℝ => 9 * s ^ (2/3 : ℝ) + 5 * (x 0)^2) t = _
  rw [deriv_add_const, deriv_const_mul_field, Real.deriv_rpow_const]
  rw [show (2/3 : ℝ) - 1 = -1/3 by norm_num]
  ring

private theorem spatial (t : ℝ) (x : Space) : lap field t x = 10 := by
  unfold lap field
  simp [Fin.sum_univ_three, Function.update, deriv_const_add, deriv_const_mul_field, deriv_id'']
  ring

private theorem smooth : ContDiffOn ℝ ⊤ field {z | 0 < z.1} := by
  apply ContDiffOn.add
  · exact contDiffOn_const.mul (contDiffOn_fst.rpow_const_of_ne (fun z hz => ne_of_gt hz))
  · exact contDiffOn_const.mul (((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).contDiffOn.pow 2)

private theorem split_power (t : ℝ) (ht : 0 < t) :
    t ^ (-1/3 : ℝ) = t ^ (-4/3 : ℝ) * t := by
  convert Real.rpow_add_one ht.ne' (-4/3) using 1
  norm_num

private theorem equation (t : ℝ) (ht : 0 < t) (x : Space) :
    deriv (fun s => dt field s x) t + 2/t * dt field t x -
      t ^ (-4/3 : ℝ) * lap field t x = 0 := by
  simp only [velocity, deriv_const_mul_field, Real.deriv_rpow_const, spatial]
  rw [show (-1/3 : ℝ) - 1 = -4/3 by norm_num, split_power t ht]
  field_simp [ht.ne']
  ring

end FLRWDust

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406523.main) := by
  intro conjecture
  obtain ⟨C, hC, T, hT, bound⟩ :=
    conjecture FLRWDust.field FLRWDust.smooth FLRWDust.equation
  let t := max T (C+1)
  have hTt : T ≤ t := le_max_left _ _
  have hCt : C+1 ≤ t := le_max_right _ _
  have ht := lt_of_lt_of_le hT hTt
  have h := bound t hTt
  have eqv : dt FLRWDust.field t = fun _ => 6 * t ^ (-1/3 : ℝ) :=
    funext (FLRWDust.velocity t)
  rw [eqv, eLpNormEssSup_const _ (NeZero.ne _), Real.enorm_eq_ofReal (by positivity)] at h
  have hp := Real.rpow_pos_of_pos ht (-4/3)
  have h' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hp.le)).mp h
  rw [FLRWDust.split_power t ht] at h'
  have hg : C < 6*t := by linarith
  have := mul_lt_mul_of_pos_right hg hp
  nlinarith only [this, h']
