import Stagnation.Grow.Pencil

/-! Fixed-parameter unstable spectrum of the weak pencil.
The sign criterion does not require a large-S approximation. -/
open Set Filter Topology Tearing
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
namespace Domain
variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] (D : Domain P k X)

def Kernel (d : ℝ) (z : ℂ) (U : X) : Prop := ∀ W, ⟪W,D.pencil d z U⟫_ℂ = 0
def Root (d : ℝ) (z : ℂ) : Prop := ∃ U, U ≠ 0 ∧ D.Kernel d z U

theorem mean_eq (U : X) : D.mean U = A (D.flux U) := rfl
theorem gap_eq (U : X) :
    D.gap U = H1.toL2 (D.flux U) - mulL G (H1.toL2 (D.disp U)) := rfl

theorem eq_zero (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) {U : X}
    (e : D.Kernel d l U) : D.cost d l U = 0 := by
  have h := (D.bar hp hk hd).T_real l U
  rw [D.cost_eq] at h
  exact Complex.ofReal_eq_zero.mp (h.symm.trans (e U))

theorem normalized_kernel (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l)
    (h : D.minimum d l = 0) :
    ∃ U, D.mean U = 1 ∧ D.Kernel d l U ∧
      ∀ V, D.Kernel d l V → V = D.mean V • U := by
  have b := D.bar hp hk hd
  obtain ⟨U,hu,-,-,uniq⟩ := b.exists_min hl
  obtain ⟨V,hv,e⟩ := (b.ker_iff hl).mpr h
  have u := uniq V fun W _ => e W
  have n : D.mean V ≠ 0 := fun z => hv (by rw [u,z,zero_smul])
  refine ⟨U,hu,fun W => ?_,fun Y hy => uniq Y fun Z _ => hy Z⟩
  have q := e W
  rw [u,map_smul,inner_smul_right] at q
  exact (mul_eq_zero.mp q).resolve_left n

theorem negative_test (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (hl : 0 < l)
    {U : X} (h : D.cost d l U < 0) : D.minimum d l < 0 := by
  obtain ⟨V,hv,-,e,-⟩ := (D.bar hp hk hd).exists_min hl
  have b := e U
  rw [cost_eq,cost_eq] at b
  have n : D.cost d l V < 0 := lt_of_not_ge fun p =>
    (b.trans_lt h).not_ge (mul_nonneg (sq_nonneg _) p)
  exact ((D.least hp hk hd hl).2 ⟨V,hv,rfl⟩).trans_lt n

theorem small_negative (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (h : 0 < slopeD k) :
    ∃ l > 0, D.minimum d l < 0 := by
  obtain ⟨U,hu,-⟩ := D.pure (outerFlux k)
  have c : Continuous (fun t => D.cost d t U) := by unfold cost; fun_prop
  have q := Qs_e hk (outerFlux k)
  rw [Qs_self,(outer_spec hk).e0,map_one,mul_one] at q
  have a : Qr k (outerFlux k) = -slopeD k := by exact_mod_cast q
  have z : D.cost d 0 U < 0 := by simp [cost,flux,hu,a,h]
  obtain ⟨l,hl,e⟩ := (Eventually.and (show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin)
    ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually (gt_mem_nhds z))).exists
  exact ⟨l,hl,D.negative_test hp hk hd hl e⟩

theorem large_positive (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) :
    ∃ l > 0, 0 < D.minimum d l := by
  let l := max (22*d^2) (1 + 352/(d^2*k^2))
  have e : 22*d^2 ≤ l := le_max_left _ _
  have hl : 0 < l := lt_of_lt_of_le (by positivity) e
  have a : 22 ≤ l*(1/d^2) := by rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]; exact e
  have b : 352 ≤ l^2*d^2*k^2 := by
    have h : 1 + 352/(d^2*k^2) ≤ l := le_max_right _ _
    have j : 1 ≤ l := (le_add_of_nonneg_right (by positivity)).trans h
    rw [mul_assoc,← div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨⟨U,hu,eq⟩,-⟩ := D.least hp hk hd hl
  refine ⟨l,hl,?_⟩
  rw [← eq]
  have f : D.flux U ≠ 0 := by
    change A (D.flux U) = 1 at hu
    intro z; rw [z,map_zero] at hu; exact zero_ne_one hu
  have n := lt_of_lt_of_le
    (mul_pos (lt_min one_pos (sq_pos_of_pos hk)) (sq_pos_of_pos (norm_pos_iff.mpr f)))
    (nk2_ge (k := k) (D.flux U))
  have g : ‖H1.toL2 (D.flux U)‖ ≤ ‖D.gap U‖ + 4*‖H1.toL2 (D.disp U)‖ := by
    rw [D.gap_eq]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl ?_)
    exact mulL_norm_le Comoving.bddG (by norm_num) (fun _ hx => Comoving.G_le_four hx) _
  have m : ‖H1.toL2 (D.flux U)‖^2 ≤ 2*‖D.gap U‖^2 + 32*‖H1.toL2 (D.disp U)‖^2 := by
    linarith [pow_le_pow_left₀ (norm_nonneg _) g 2,
      sq_nonneg (‖D.gap U‖ - 4*‖H1.toL2 (D.disp U)‖)]
  unfold cost Qr
  rw [show nk2 k (D.disp U) = ‖H1.d (D.disp U)‖^2+k^2*‖H1.toL2 (D.disp U)‖^2 from rfl]
  linarith only [n,m,(abs_le.mp (Vq_abs_le (D.flux U))).2,
    mul_le_mul_of_nonneg_right a (sq_nonneg ‖D.gap U‖),
    mul_le_mul_of_nonneg_right b (sq_nonneg ‖H1.toL2 (D.disp U)‖),
    show 0 ≤ l*(P*d^4*‖D.lap U‖^2) by positivity,
    show 0 ≤ l^2*d^2*‖H1.d (D.disp U)‖^2 by positivity]

theorem root_iff (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) :
    (∃ z : ℂ, 0 < z.re ∧ D.Root d z) ↔ 0 < slopeD k := by
  have b := D.bar hp hk hd
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨l,hl,-,e⟩ := (b.ker_char hz).mp h
    have t := (b.m_strictMono (half_pos hl) hl (half_lt_self hl)).trans_eq e
    obtain ⟨⟨U,-,u⟩,-⟩ := D.least hp hk hd (half_pos hl)
    have h : D.cost d (l/2) U < 0 := u.trans_lt t
    rw [cost,Q_split hk] at h
    have p : D.flux U - H1.f (D.flux U) 0 • outerFlux k ∈ H10 := by
      rw [mem_H10,H1.f_sub,H1.f_smul,(outer_spec hk).e0]; ring
    have v := Qr_ge k ⟨_,p⟩
    by_contra! h'
    have := nk2_nonneg k (D.disp U)
    exact h.not_ge (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (neg_nonneg.mpr h') (sq_nonneg _)) (le_trans (by positivity) v))
        (by positivity)) (by positivity))
  intro h
  obtain ⟨a,ha,u⟩ := D.small_negative hp hk hd h
  obtain ⟨c,hc,v⟩ := D.large_positive hp hk hd
  obtain ⟨s,hs,-,e,-⟩ := b.zero_unique ha hc u v
  exact ⟨s,ha.trans hs,(b.ker_iff (ha.trans hs)).mpr e⟩

theorem frozen (hp : 0 ≤ P) (hk : 0 < k) (hd : 0 < d) (h : 0 < slopeD k) :
    ∃ l : ℝ, 0 < l ∧ ∃ U, D.mean U = 1 ∧ D.Kernel d l U ∧ D.minimum d l = 0 ∧
      ∀ z : ℂ, 0 < z.re → ∀ V, V ≠ 0 → D.Kernel d z V →
        z = l ∧ V = D.mean V • U := by
  have b := D.bar hp hk hd
  obtain ⟨z,hz,r⟩ := (D.root_iff hp hk hd).mpr h
  obtain ⟨l,hl,-,e⟩ := (b.ker_char hz).mp r
  obtain ⟨U,hu,u,f⟩ := D.normalized_kernel hp hk hd hl e
  refine ⟨l,hl,U,hu,u,e,fun w hw V hv v => ?_⟩
  obtain ⟨s,hs,rfl,q⟩ := (b.ker_char hw).mp ⟨V,hv,v⟩
  have a := b.m_strictMono.injOn hs hl (q.trans e.symm)
  subst s
  exact ⟨rfl,f V v⟩

end Domain

theorem unstable_near_zero :
    ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ 0 < slopeD k := by
  filter_upwards [self_mem_nhdsWithin,
    slope_limit.eventually (lt_mem_nhds (div_pos one_pos J_pos))] with k hk h
  exact ⟨hk,pos_of_mul_pos_right h (sq_nonneg k)⟩

end Stagnation.Grow
