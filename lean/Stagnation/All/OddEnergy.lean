import Stagnation.All.Factor

/-! Odd flux: applying the weighted identity with h = 11 and l = 1
controls the derivative of the indefinite form by the form itself. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All

theorem potD_ae (s : ℝ) (u : L2) :
    ∀ᵐ x ∂μp, potD s u x = (qdot s x : ℂ)*u x := by
  let a := mulL (scaled V (time s)) u
  let b := mulL (scaled z (time s)) u
  rw [potD,sub_apply,smul_apply,smul_apply]
  filter_upwards [Lp.coeFn_sub ((-2*r s^4) • a) (r s^4 • b),Lp.coeFn_smul (-2*r s^4) a,
    Lp.coeFn_smul (r s^4) b,mulL_ae (scaled_bdd bddV V_cont (time s)) u,
    mulL_ae (scaled_bdd bddZ z_cont (time s)) u] with x c d e f g
  dsimp only [a,b] at c d e
  rw [c,Pi.sub_apply,d,e,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,Complex.real_smul,f,g]
  unfold scaled qdot r; push_cast; ring

theorem integrates_mul (u : L2) {f : ℝ → ℂ} (e : ∀ᵐ x ∂μp, u x = f x)
    (A : Mult) (a : ℝ → ℝ) (h : ∀ᵐ x ∂μp, A u x = (a x:ℂ) * u x) :
    Integrates (fun x => a x * ‖f x‖^2) (⟪u,A u⟫_ℂ).re := by
  apply Integrates.pairing
  filter_upwards [h,e] with x i j
  rw [i,j,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.ofReal_re]

theorem integrates_free (s : ℝ) (u : H10) :
    Integrates (free s u) (‖dx H10 u‖^2 - (⟪val H10 u,pot s (val H10 u)⟫_ℂ).re) :=
  (Integrates.sq (u := H1.d u) (Eventually.of_forall fun _ => rfl)).sub
    (integrates_mul _ (H1.ae_eq u) (pot s) (q s) (pot_ae s _))

def jt (s : ℝ) (u : H10) : H10 := ⟨mulH (qC1 s) u,by
  rw [mem_H10,mulH_f (qC1 s) _ le_rfl,mem_H10.mp u.2,mul_zero]⟩

theorem jt_val (s : ℝ) (u : H10) : val H10 (jt s u) = pot s (val H10 u) := by
  change H1.toL2 (mulH (qC1 s) u) = _
  rw [mulH_toL2,mul_q]; rfl

theorem jt_dx (s : ℝ) (u : H10) : dx H10 (jt s u) =
    mulL (qx s) (val H10 u) + pot s (dx H10 u) := by
  change H1.d (mulH (qC1 s) u) = _
  rw [mulH_dL2,mul_q]; rfl

theorem jt_cont {u : ℝ → H10} (cu : Continuous u) :
    Continuous (fun s => jt s (u s)) := by
  have a := (val H10).continuous.comp cu
  have g := (dx H10).continuous.comp cu
  have e := pot_cont.clm_apply a
  have f := (qx_cont.clm_apply a).add (pot_cont.clm_apply g)
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have p := ((e.tendsto s).sub_const (pot s (val H10 (u s)))).norm.pow 2
  have l := ((f.tendsto s).sub_const
    (mulL (qx s) (val H10 (u s)) + pot s (dx H10 (u s)))).norm.pow 2
  have t := (p.add l).sqrt
  simp only [Pi.add_apply,Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,Real.sqrt_zero] at t
  refine t.congr fun y => ?_
  rw [← jt_val,← jt_val,← jt_dx,← jt_dx,← map_sub,← map_sub]
  change √(‖H1.toL2 ((jt y (u y) - jt s (u s):H10) : H1)‖^2 +
    ‖H1.d ((jt y (u y) - jt s (u s):H10) : H1)‖^2) = _
  rw [← H1.norm_sq,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem integrates_drift (s : ℝ) (u : H10) :
    Integrates (drift s u) ((⟪dx H10 u,dx H10 (jt s u)⟫_ℂ).re -
      ‖pot s (val H10 u)‖^2 + (⟪val H10 u,potD s (val H10 u)⟫_ℂ).re / 2) := by
  have a : ∀ᵐ x ∂μp, val H10 u x = H1.f u x := H1.ae_eq u
  have i := integrates_mul (dx H10 u) (f := fun x => H1.d u x)
    (Eventually.of_forall fun _ => rfl) (pot s) (q s) (pot_ae s _)
  have j : Integrates (fun x => qx s x * (H1.f u x * conj (H1.d u x)).re)
      (⟪dx H10 u,mulL (qx s) (val H10 u)⟫_ℂ).re := by
    apply Integrates.pairing
    filter_upwards [a,mulL_ae (qC1 s).bm' (val H10 u)] with x b c
    rw [c,b,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  have k : ∀ᵐ x ∂μp, pot s (val H10 u) x = (q s x:ℂ)*H1.f u x := by
    filter_upwards [a,pot_ae s (val H10 u)] with x b c
    rw [c,b]; rfl
  have l := integrates_mul _ a (potD s) (qdot s) (potD_ae s _)
  rw [jt_dx,inner_add_right,Complex.add_re,add_comm (⟪_,mulL _ _⟫_ℂ).re]
  exact ((i.add j).sub (Integrates.sq k)).add (l.div 2)

theorem odd_free (s : ℝ) (u : H10) :
    (⟪val H10 u,pot s (val H10 u)⟫_ℂ).re ≤ ‖dx H10 u‖^2 := by
  have h := factor (a := u) (h := 1) (l := 0) (fun _ _ => by simp)
    (integrates_free s u) (integrates_drift s u)
  linarith

theorem odd_cost (s : ℝ) {b : ℝ} (hb : 0 ≤ b) (u : H10) :
    cost potential b s u (jt s u) ≤ 11*corrected potential b s u := by
  have h := factor (a := u) (h := 11) (l := 1)
    (fun _ p => by linarith [(abs_le.mp (q_bound s p)).1])
    (integrates_free s u) (integrates_drift s u)
  have k : -(11 * ‖val H10 u‖^2) ≤ (⟪val H10 u,pot s (val H10 u)⟫_ℂ).re := by
    have e := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm
      (𝕜 := ℂ) (val H10 u) (pot s (val H10 u))).trans
        (mul_le_mul_of_nonneg_left (pot_bound s _) (norm_nonneg _)))
    linarith only [(abs_le.mp e).1,mul_le_mul_of_nonneg_right
      (show r s^2 ≤ 1 from pow_le_one₀ (r_pos _).le (r_le _)) (sq_nonneg ‖val H10 u‖)]
  simp only [cost,potential,form,jt_val,corrected,quad,en,← two_smul ℝ,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h,mul_le_mul_of_nonneg_left k hb]

abbrev Other := H10 × Wave.Even

theorem odd_bill (S K s : ℝ) (x : Other) :
    bill potential S K s x (jt s x.1) ≤ 22*energy potential S K s x := by
  have p : 0 ≤ c S K s := sq_nonneg _
  have a := odd_cost s p x.1
  rw [bill,show potential.op s = pot s from rfl,sub_self,zero_apply,inner_zero_left,
    Complex.zero_re,mul_zero,add_zero,energy]
  linarith only [a,en_nonneg p x.2]

theorem odd_energy {P S K T : ℝ} (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K)
    {x : Other} {y : ℝ → Other} (d : Differential H10 Wave.Even P S K x y) (ht : 0 ≤ T) :
    energy potential S K T (y T) ≤ energy potential S K 0 x * Real.exp (22*T) := by
  obtain ⟨u,cu,du,e⟩ := extend_solution d
  have a := energy_cont potential S K cu
  have k := bounded_gronwall a (by norm_num : (0:ℝ) ≤ 22)
    (fun s p => energy_integral potential le_rfl (Or.inl le_rfl) hp hs hk du cu
      (jt_cont cu.fst) (continuous_const.mul a) p.1 (fun t _ => odd_bill S K t (u t))) ht
  rwa [du.1,e T ht] at k

end Stagnation.All
