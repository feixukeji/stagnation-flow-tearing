import Stagnation.Grow.Physical

/-! The polynomial prefactor, the uniform alignment delay, and a
monotone modulus for the error in the exponential. -/
open Set Filter Topology
noncomputable section
namespace Stagnation.Grow
variable {P S K T a b t C D ε : ℝ}

theorem modulus (G : ℝ → ℝ → Prop) (h : ∀ ε > 0, ∀ᶠ S in atTop, G S ε)
    (m : ∀ S, ∀ x y, x ≤ y → G S x → G S y) :
    ∃ e : ℝ → ℝ, Antitone e ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ S in atTop, G S (e S) := by
  obtain ⟨s,w⟩ := eventually_atTop.mp (h 1 one_pos)
  let r := fun x : ℝ => max (max 1 s) x
  have rm : Monotone r := fun _ _ h => max_le_max_left _ h
  have rp (x : ℝ) : 0 < r x := one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let A := fun x => {ε : ℝ | 0 < ε ∧ ∀ y ≥ r x, G y ε}
  have b (x) : BddBelow (A x) := ⟨0,fun ε h => h.1.le⟩
  have n (x) : (A x).Nonempty := ⟨1,one_pos,fun y h => w y
    ((le_max_right _ _).trans ((le_max_left _ _).trans h))⟩
  have p (x) : 0 ≤ sInf (A x) := le_csInf (n _) fun _ h => h.1.le
  have a : Antitone (fun x => sInf (A x)) := by
    intro x y h
    exact csInf_le_csInf (b _) (n _) fun ε hε => ⟨hε.1,fun t ht => hε.2 _ ((rm h).trans ht)⟩
  have l : Tendsto (fun x => sInf (A x)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun y hy => Eventually.of_forall fun x => hy.trans_le (p x),
      fun y hy => ?_⟩
    obtain ⟨z,hz⟩ := eventually_atTop.mp (h _ (half_pos hy))
    filter_upwards [eventually_ge_atTop z] with x hx
    exact (csInf_le (b x) (show y/2 ∈ A x from ⟨half_pos hy,fun t ht =>
      hz t (hx.trans ((le_max_right _ _).trans ht))⟩)).trans_lt (half_lt_self hy)
  have rt : Tendsto r atTop atTop := tendsto_atTop_mono (fun x => le_max_right _ _) tendsto_id
  refine ⟨fun x => sInf (A x) + 1/r x,fun x y h =>
    add_le_add (a h) (one_div_le_one_div_of_le (rp x) (rm h)),?_,?_⟩
  · simpa only [add_zero] using l.add (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop rt)
  filter_upwards [eventually_ge_atTop (max 1 s)] with x hx
  obtain ⟨ε,hε,e⟩ := exists_lt_of_csInf_lt (n x)
    (lt_add_of_pos_right _ (one_div_pos.mpr (rp x)))
  exact m _ _ _ e.le (hε.2 x (max_le hx le_rfl))

theorem log_scale (hs : 0 < S) (hk : 0 < K) :
    Real.log (scaleSq S K) = -2 * (Real.log (β^(1/3:ℝ)) + multiplier S K) := by
  have p := All.sheet_pos hs hk
  have w := width_pos hk
  have h := β_pos
  have e := congrArg Real.log (multiplier_eq hs hk)
  rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_mul w.ne' (by positivity),
    Real.log_sqrt p.le,Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at e
  rw [scaleSq,Real.log_mul p.ne' (by positivity),Real.log_pow]; push_cast
  linarith

def allowance (B C : ℝ) := |Real.log (β^(1/3:ℝ))| + Real.log B + C

theorem allowance_nn {B : ℝ} (h : 1 ≤ B) (hc : 0 ≤ C) : 0 ≤ allowance B C :=
  add_nonneg (add_nonneg (abs_nonneg _) (Real.log_nonneg h)) hc

theorem convert_gain (hs : 0 < S) (hk : 0 < K) {B : ℝ} (hB : 1 ≤ B)
    (hc : 0 ≤ C) (h :
      scaleSq S K * gain P S K t^2 ≤ B * Real.exp (twice P S K t+(C+2*ε*speed K*t)) ∧
      (D ≤ speed K*t → Real.exp (twice P S K t-(C+2*ε*speed K*t)) ≤
        B*(scaleSq S K * gain P S K t^2))) :
    let L := multiplier S K + phaseIntegral P S K t
    let R := allowance B C + (ε*unit)*(K^(2/3:ℝ)*t)
    gain P S K t ≤ Real.exp (L+R) ∧
      (max 1 (D/unit) ≤ K^(2/3:ℝ)*t → Real.exp (L-R) ≤ gain P S K t) := by
  have p := scaleSq_pos hs hk
  have b := one_pos.trans_le hB
  have j := Real.log_nonneg hB
  let f := gain P S K t
  have fn : 0 ≤ f := norm_nonneg _
  intro L R
  have h0 := speed_eq hk
  have a := le_abs_self (Real.log (β^(1/3:ℝ)))
  have g := neg_le_abs (Real.log (β^(1/3:ℝ)))
  constructor
  · refine le_of_sq_le_sq (le_of_mul_le_mul_left (h.1.trans ?_) p) (Real.exp_pos _).le
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul b.ne' (by positivity),Real.log_exp,Real.log_mul p.ne' (by positivity),
      log_scale hs hk,Real.log_pow,Real.log_exp,twice,h0]
    unfold L R allowance
    push_cast; linarith
  intro hd
  have e : D ≤ speed K*t := by
    rw [h0,mul_assoc]
    have v := (div_le_iff₀ unit_pos).mp ((le_max_right _ _).trans hd)
    exact v.trans_eq (mul_comm _ _)
  apply le_of_sq_le_sq _ fn
  apply le_of_mul_le_mul_left _ (mul_pos b p)
  rw [mul_assoc B _ (gain _ _ _ _ ^ 2)]
  refine le_trans ?_ (h.2 e)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (mul_pos b p).ne' (by positivity),Real.log_mul b.ne' p.ne',
    log_scale hs hk,Real.log_pow,Real.log_exp,Real.log_exp,twice,h0]
  unfold L R allowance
  push_cast; linarith

def BandAt (P T a b C D S ε : ℝ) : Prop :=
  ∀ K ∈ Icc (a*S^(3/8:ℝ)) (b*freqScale S), ∀ t ∈ Icc 0 T,
    let L := multiplier S K + phaseIntegral P S K t
    let R := C + ε*(K^(2/3:ℝ)*t)
    gain P S K t ≤ Real.exp (L+R) ∧ (D ≤ K^(2/3:ℝ)*t → Real.exp (L-R) ≤ gain P S K t)

theorem band_mono (ha : 0 < a) (hs : 0 < S) {ε' : ℝ} (h : ε ≤ ε')
    (v : BandAt P T a b C D S ε) : BandAt P T a b C D S ε' := by
  intro K hk t ht
  have k := (show 0 < a*S^(3/8:ℝ) by positivity).trans_le hk.1
  have e := mul_le_mul_of_nonneg_right h (mul_nonneg (Real.rpow_nonneg k.le (2/3:ℝ)) ht.1)
  obtain ⟨u,l⟩ := v K hk t ht
  exact ⟨u.trans (Real.exp_le_exp.mpr (by linarith)),fun d =>
    (Real.exp_le_exp.mpr (by linarith)).trans (l d)⟩

theorem growingBand (hp : 0 ≤ P) (ht : 0 < T) : GrowingBand P T := by
  intro a b ha hab
  obtain ⟨C,hC,D,hD,B,hB,v⟩ := gain_sq hp ht (ha.trans_le hab)
  let A := allowance B C
  let L := max 1 (D/unit)
  let G := fun S ε => 0 < S → BandAt P T a b A L S ε
  have h (ε : ℝ) (he : 0 < ε) : ∀ᶠ S in atTop, G S ε := by
    have k := unit_pos
    obtain ⟨y,hy⟩ := eventually_atTop.mp (v _ (div_pos he k))
    have f : Tendsto (fun S : ℝ => a*S^(3/8:ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/8)).const_mul_atTop ha
    filter_upwards [f.eventually (eventually_ge_atTop y),eventually_ge_atTop 1,
      probe_order ha] with S u s p
    intro hs K hk t h
    have kp := (show 0 < a*S^(3/8:ℝ) by positivity).trans_le hk.1
    have q : normalized S K ≤ b :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hs _)).mpr hk.2
    have g := convert_gain hs kp hB hC (hy _ (u.trans hk.1) _ s q (p K hk.1) t h)
    rw [div_mul_cancel₀ _ k.ne'] at g
    exact g
  obtain ⟨e,he,l,g⟩ := modulus G h (fun _ _ _ h u hs => band_mono ha hs h (u hs))
  refine ⟨A,allowance_nn hB hC,L,le_max_left _ _,e,he,l,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with S a s using a s

end Stagnation.Grow
