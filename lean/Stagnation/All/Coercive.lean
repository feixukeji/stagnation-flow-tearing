import Stagnation.All.Trace

/-! Coercivity with a single local square mean. First choose the Young
constant, then the subinterval used to estimate the trace, then the
coefficient of the penalty. -/
open Set Filter Topology Tearing
open Stagnation.Comoving
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.All
variable {D L M S K T s b l : ℝ}

theorem young_trace (hb : 0 < b) (hM : 0 < M) (a : H1) (s : ℝ) :
    M*(2*r s*(conj (trace a)*amplitude s a).re) ≤
      2*M^2*(‖trace a‖^2/b) + (b*‖amplitude s a‖^2)/2 := by
  have j := Complex.re_le_norm (conj (trace a) * amplitude s a)
  rw [norm_mul,RCLike.norm_conj] at j
  have e := (mul_le_mul_of_nonneg_left j (r_pos s).le).trans
    (mul_le_of_le_one_left (by positivity) (r_le s))
  have k : 2*M*(‖trace a‖*‖amplitude s a‖) ≤
      2*M^2*(‖trace a‖^2/b) + b*‖amplitude s a‖^2/2 := by
    field_simp
    linarith only [sq_nonneg (2*M*‖trace a‖-b*‖amplitude s a‖)]
  linarith only [mul_le_mul_of_nonneg_left e hM.le,k]

def fixed (L b l : ℝ) : Correction where
  op := fun s => pot s - ((L/(b*l):ℝ):ℂ) • cut l
  dot := potD
  cont := pot_cont.sub continuous_const
  dcont := potD_cont
  der := fun _ h => (pot_deriv h).sub_const _
  sym := by
    intro s x y
    rw [sub_apply,sub_apply,smul_apply,smul_apply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,pot_sym,cut_sym]

theorem fixed_eq (L b l S K s : ℝ) (x : Tear) :
    energy (fixed L b l) S K s x = energy potential S K s x + L*penalty b l x.1 := by
  have e : (⟪val Wave.Even x.1,cut l (val Wave.Even x.1)⟫_ℂ).re =
      ‖cut l (val Wave.Even x.1)‖^2 := by
    rw [← re_self,cut_sym,cut_cut]
  rw [energy_eq,energy,corrected,quad]
  simp only [fixed,sub_apply,smul_apply,inner_sub_right,inner_smul_right,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,e]
  rw [total,penalty]
  change _ = _ + L*(‖cut l (val Wave.Even x.1)‖^2/(b*l))
  ring

theorem absorption {N Z P A R E M H F : ℝ}
    (m : 1 ≤ M) (z : 0 ≤ Z) (p : 0 ≤ P) (r : 0 ≤ R)
    (n : N = Z+P+A) (a : A ≤ (M-1)*(Z+P+R))
    (e : M*(Z-E) ≤ 2*M^2*P + A/2)
    (h : H = M+2*M^2) (v : H*P ≤ F*R + N/4) :
    N+R ≤ 4*M*(E + ((F+M+1)/M)*R) := by
  have y := one_pos.trans_le m
  have g : M*((F+M+1)/M)*R = (F+M+1)*R := by field_simp
  subst H
  linarith only [z,p,n,a,e,v,r,g]

def Valid (T L D : ℝ) : Prop :=
  1 ≤ L ∧ 1 ≤ D ∧ ∀ S K s b l, s ∈ Icc 0 (clock T) → b ∈ Ioc (0:ℝ) 1 →
    l ∈ Ioc (0:ℝ) b → Supported S K s b l → ∀ x : Tear,
    size S K s b x + penalty b l x.1 ≤ D * energy (fixed L b l) S K s x

theorem coercive (T : ℝ) : ∃ L D, Valid T L D := by
  obtain ⟨C,d⟩ := controls
  have cp := d.pos
  let M := 108*Real.exp T^2*(C+2)+1
  have m : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have mp := one_pos.trans_le m
  let H := M+2*M^2
  have h : 1 ≤ H := m.trans (le_add_of_nonneg_right (by positivity))
  have hp := one_pos.trans_le h
  let ε := 1/(12*H*C)
  have he : ε ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold ε; positivity,(div_le_one (by positivity)).mpr
      (by nlinarith [d.one,mul_le_mul h d.one one_pos.le hp.le])⟩
  have ep := he.1
  let F := H*(3/ε)
  let L := (F+M+1)/M
  have fp : 0 < F := by unfold F; positivity
  have lp : 1 ≤ L := (one_le_div mp).mpr (by linarith)
  refine ⟨L,4*M,lp,by linarith,?_⟩
  intro S K s b l e hb hl j x
  have p := hb.1
  have n := bulk_nn S K s x
  have v := d.amp e hb hl.1 j x
  have w := young_trace p mp x.1 s
  have i := mul_le_mul_of_nonneg_left (d.trace_estimate hb hl he S K s x) hp.le
  rw [fixed_eq]
  refine absorption (Z := bulk S K s x) (P := ‖trace x.1‖^2/b)
    (A := b*‖amplitude s x.1‖^2) (H := H) (F := F) m n (by positivity)
    (penalty_nn p hl.1 _) rfl ?_ ?_ rfl ?_
  · simpa only [M,add_sub_cancel_right] using v
  · rw [diagonal,sub_sub_cancel]; exact w
  have a : H*(3*ε*C) = 1/4 := by unfold ε; field_simp; ring
  rw [mul_add,← mul_assoc,← mul_assoc H (3*ε*C),a] at i
  unfold F; linarith only [i]

theorem size_total (d : Control D) (hb : b ∈ Ioc (0:ℝ) 1) (S K s : ℝ) (x : Tear) :
    b * total S K s x ≤ D * size S K s b x := by
  have p := hb.1
  have z := d.deriv s x.1
  have i : b*‖trace x.1‖^2 ≤ ‖trace x.1‖^2/b := by
    rw [le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ p.le hb.2 (n := 2))
      (sq_nonneg ‖trace x.1‖)]
  have m := mul_le_of_le_one_left (remSq_nn s x.1) hb.2
  have k : b ≤ D := hb.2.trans d.one
  have t : ‖dx Wave.Even x.1‖^2 = ‖H1.d x.1‖^2 := rfl
  rw [size,bulk,total]
  change b*(‖H1.d x.1‖^2+c S K s*‖val Wave.Even x.1‖^2+_) ≤ _
  linarith only [mul_le_mul_of_nonneg_left z p.le,mul_le_mul_of_nonneg_left i d.pos.le,
    mul_le_mul_of_nonneg_left m d.pos.le,mul_le_mul_of_nonneg_right k
      (mul_nonneg (show 0 ≤ c S K s from sq_nonneg _) (sq_nonneg ‖val Wave.Even x.1‖)),
    mul_le_mul_of_nonneg_right k (en_nonneg (show 0 ≤ c S K s from sq_nonneg _) x.2)]

end Stagnation.All
