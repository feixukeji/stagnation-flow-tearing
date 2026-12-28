import Stagnation.All.Local

/-! Spatial bounds for the two dilation derivatives of V. We use the
Riccati equation on x > 0, avoiding an asymptotic expansion of G. -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
noncomputable section
namespace Stagnation.All

def z (x : ℝ) := (V x-1) - (V x-1)^2 - x^2*V x
def zz (x : ℝ) := (1-2*(V x-1)-x^2)*z x - 2*x^2*V x

theorem z_cont : Continuous z := by have := V_cont; unfold z; fun_prop
theorem zz_cont : Continuous zz := by have := V_cont; have := z_cont; unfold zz; fun_prop

theorem V_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt V (z x/x) x := by
  have e : V =ᶠ[𝓝 x] (fun y => 1+y*logD y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using if_neg (ne_of_gt hy)
  refine ((((hasDerivAt_id' x).fun_mul (logD_deriv hx)).const_add 1).congr_of_eventuallyEq
    e).congr_deriv ?_
  rw [z,e.eq_of_nhds]
  field_simp; ring

theorem z_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt z (zz x/x) x := by
  have d := V_deriv hx
  have h := d.sub_const 1
  refine ((h.fun_sub (h.pow 2)).fun_sub ((hd_sq x).fun_mul d)).congr_deriv ?_
  unfold zz
  field_simp; ring

private theorem barrier {f w : ℝ → ℝ} {C : ℝ}
    (d : ∀ x > 0, HasDerivAt f (w x) x)
    (e : ∀ x, 0 < x → x ≤ 8 → f x ≤ C)
    (n : ∀ x ≥ 8, C ≤ f x → w x ≤ 0) : ∀ x > 0, f x ≤ C := by
  intro x hx
  rcases le_or_gt x 8 with h|h
  · exact e x hx h
  by_contra! p
  have cf : ContinuousOn f (Icc 8 x) := fun y hy =>
    (d y (by linarith [hy.1])).continuousAt.continuousWithinAt
  let K := Icc 8 x ∩ f ⁻¹' Iic C
  have ck : IsCompact K := by
    have k : K = Icc 8 x ∩ ((Icc 8 x).restrict f ∘ Set.projIcc 8 x h.le) ⁻¹' Iic C := by
      ext y
      simp only [K,mem_inter_iff,mem_preimage,Function.comp_apply]
      exact and_congr_right fun hy => by rw [Set.projIcc_of_mem _ hy]; rfl
    rw [k]
    exact isCompact_Icc.inter_right (isClosed_Iic.preimage
      ((continuousOn_iff_continuous_restrict.mp cf).comp continuous_projIcc))
  obtain ⟨a,ha,ma⟩ := ck.exists_isMaxOn
    ⟨8,⟨le_rfl,h.le⟩,e 8 (by norm_num) le_rfl⟩ continuousOn_id
  have pa : f a ≤ C := ha.2
  have ax : a < x := ha.1.2.lt_of_ne (fun q => by rw [q] at pa; linarith)
  obtain ⟨b,hb,db⟩ := exists_deriv_eq_slope f ax
    (cf.mono (Icc_subset_Icc_left ha.1.1))
    (fun y hy => (d y (by linarith [hy.1,ha.1.1])).differentiableAt.differentiableWithinAt)
  have bp : 8 ≤ b := ha.1.1.trans hb.1.le
  have cb : C ≤ f b :=
    le_of_not_gt fun l => hb.1.not_ge (ma (show b ∈ K from ⟨⟨bp,hb.2.le⟩,l.le⟩))
  rw [(d b (by linarith)).deriv] at db
  exact (n b bp cb).not_gt (db.symm ▸ div_pos (sub_pos.mpr (pa.trans_lt p)) (sub_pos.mpr ax))

private theorem decay {f g w : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (d : ∀ x > 0, HasDerivAt f (w x/x) x)
    (b : ∀ x > 0, |f x| ≤ A)
    (a : ∀ x > 0, |g x| ≤ 26)
    (e : ∀ x > 0, |w x - (g x - x^2)*f x| ≤ A)
    {x : ℝ} (hx : 0 < x) : x^2 * |f x| ≤ 64*A := by
  have u : ∀ ε : ℝ, |ε| = 1 → x^2 * (ε * f x) ≤ 64*A := by
    intro ε he
    refine barrier (f := fun y => y^2*(ε*f y))
      (w := fun y => y * (2*(ε*f y) + ε*w y)) ?_ ?_ ?_ x hx
    · intro y hy
      refine ((hd_sq y).fun_mul ((d _ hy).const_mul ε)).congr_deriv ?_
      field_simp
    · intro y hy hy8
      have le : ε * f y ≤ A := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul,he,one_mul]; exact b y hy
      exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) hA.le)
    intro y hy hyf
    have yp : 0 < y := by linarith
    have fy := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : 0 < 64*A) hyf)
      (sq_nonneg _)
    have c : ε*(w y - (g y-y^2)*f y) ≤ A := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,he,one_mul]; exact e _ yp
    have l : 2 + g y ≤ y^2/2 := by nlinarith [(abs_le.mp (a y yp)).2]
    apply mul_nonpos_of_nonneg_of_nonpos yp.le
    linarith only [mul_le_mul_of_nonneg_right l fy.le,hyf,c,hA]
  rcases le_total 0 (f x) with h|h
  · simpa [abs_of_nonneg h] using u 1 (by norm_num)
  simpa [abs_of_nonpos h] using u (-1) (by norm_num)

theorem V_decay {x : ℝ} (hx : 0 < x) : x^2 * |V x| ≤ 64*200 := by
  refine decay (g := fun _ => 0) (by norm_num) (fun _ h => V_deriv h)
    (fun y hy => (V_le hy.le).trans (by norm_num)) (fun _ _ => by norm_num) ?_ hx
  intro y hy
  rw [z,abs_le]
  have h := abs_le.mp (V_le hy.le)
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem z_bound {x : ℝ} (hx : 0 < x) : |z x| ≤ 13000 := by
  have g := abs_le.mp (V_le hx.le)
  have v := V_decay hx
  rw [← abs_of_nonneg (sq_nonneg x),← abs_mul,abs_le] at v
  rw [z,abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr g.1) (sub_nonneg.mpr g.2)]

theorem z_decay {x : ℝ} (hx : 0 < x) : x^2 * |z x| ≤ 64*26000 := by
  refine decay (g := fun y => 1-2*(V y-1)) (by norm_num) (fun _ h => z_deriv h)
    (fun y hy => (z_bound hy).trans (by norm_num)) ?_ ?_ hx
  · intro y hy
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (V_le hy.le)).1,(abs_le.mp (V_le hy.le)).2]
  intro y hy
  rw [zz,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg y)]
  norm_num
  linarith [V_decay hy]

theorem zz_bound {x : ℝ} (hx : 0 < x) : |zz x| ≤ 2100000 := by
  have c : |1-2*(V x-1)| ≤ 26 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (V_le hx.le)).1,(abs_le.mp (V_le hx.le)).2]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have a := abs_sub (1-2*(V x-1)) (x^2)
  rw [abs_of_nonneg (sq_nonneg x)] at a
  linarith [mul_le_mul_of_nonneg_right
    (a.trans (add_le_add_left c _)) (abs_nonneg (z x)),z_bound hx,z_decay hx,V_decay hx]

end Stagnation.All
