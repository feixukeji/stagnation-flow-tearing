import Stagnation.Grow.Path
import Stagnation.All.High

/-! Convert the trajectory estimate back to physical energy. -/
open Tearing Set Filter Topology Stagnation.Comoving
noncomputable section
namespace Stagnation.Grow
variable {P S K T a b t : ℝ}

def scaleSq (S K : ℝ) := All.sheet S K * width K^2
theorem scaleSq_pos (hs : 0 < S) (hk : 0 < K) : 0 < scaleSq S K :=
  mul_pos (All.sheet_pos hs hk) (sq_pos_of_pos (width_pos hk))

theorem width_bounds (hk : 0 < K) (ht : t ∈ Icc 0 T) :
    width K ≤ current K t ∧ current K t ≤ width K * Real.exp (T/3) := by
  rw [current_eq hk]
  exact ⟨le_mul_of_one_le_right (width_pos hk).le (Real.one_le_exp (by linarith [ht.1])),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) (width_pos hk).le⟩

theorem physical_initial (S K : ℝ) (u : Block) :
    physicalSq S K 0 u = phys (All.sheet S K) (vec u) := by
  rw [All.physical_zero,total,c0 (k := All.sheet S K) rfl]; rfl

theorem physical_upper :
    ∃ A ≥ 1, ∀ {S K t T : ℝ}, 0 < S → 0 < K → t ∈ Icc 0 T →
    All.sheet S K ≤ 1 → current K t ≤ 1 →
    ∀ x : ℝ → HH, ∀ Z > 0, pathN S K x t ≤ Z * pathN S K x 0 →
    scaleSq S K * phys (Wave.κ S K t) (x t) ≤
      A * Z * phys (All.sheet S K) (x 0) := by
  obtain ⟨B,hB,i⟩ := N_input
  obtain ⟨C,hC,j⟩ := phys_le_N
  have bp := one_pos.trans_le hB
  have cp := one_pos.trans_le hC
  refine ⟨B*C,one_le_mul_of_one_le_of_one_le hB hC,?_⟩
  intro S K t T hs hk ht sk ct x Z z g
  have k := All.sheet_pos hs hk
  have w := width_pos hk
  have a := (width_bounds hk ht).1
  have u := i _ ⟨k,sk⟩ _ ⟨w,a.trans ct⟩ (x 0)
  have m := j (Wave.κ S K t) _ ⟨current_pos hk _,ct⟩ (x t)
  have f := mul_le_mul_of_nonneg_right a (phys_nn (Wave.κ S K t) (x t))
  rw [pathN,pathN,current_zero,sheet_initial] at g
  unfold scaleSq
  linarith only [mul_le_mul_of_nonneg_left (f.trans m) (mul_pos k w).le,
    mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ All.sheet S K*width K*C),
    mul_le_mul_of_nonneg_left u (mul_pos cp z).le]

theorem physical_lower (hp : 0 ≤ P) (ht : 0 < T) (C : ℝ) :
    ∃ B > 0, ∃ δ > 0, ∀ {S K t : ℝ}, 0 < S → 0 < K → t ∈ Icc 0 T →
    current K t ≤ δ → ∀ Z > 0, (∀ x, Track P S K x → pathEntry S K x 0 →
      Z*pathN S K x 0 ≤ pathN S K x t ∧ pathN S K x t ≤ Real.exp (2*C)*(-pathE S K x t)) →
    Z ≤ B * (scaleSq S K * gain P S K t ^ 2) := by
  obtain ⟨δ,hδ,B,hB,b⟩ := negative_visible (inv_pos.mpr (Real.exp_pos (2*C)))
  refine ⟨B*Real.exp (T/3),by positivity,δ,hδ,?_⟩
  intro S K t hs hk h c Z hz g
  have k := All.sheet_pos hs hk
  let u := block (seed k)
  obtain ⟨A,d,-,-⟩ := (both_parities hp hs hk).1
  let y := fun s => A s u
  have i : Differential Wave.Even H10 P S K u y := d u
  let x := sheetPath y
  have e : x 0 = seed k := path_zero i
  have p : pathEntry S K x 0 := by
    rw [pathEntry,e,sheet_initial]
    exact Or.inr ⟨k,rfl⟩
  obtain ⟨l,j⟩ := g x (track_of_block hs hk i) p
  have a := b _ ⟨current_pos hk t,c⟩ (Wave.κ S K t) (x t) ((inv_mul_le_iff₀
    (Real.exp_pos _)).mpr j)
  have m : phys (Wave.κ S K t) (x t) ≤ gain P S K t^2 * All.sheet S K := by
    have v := gain_lower hp hs hk h.1 i
    simpa only [u,vec_block,seed_phys] using v
  rw [pathN,pathN,e,sheet_initial,current_zero] at l
  have v := width_pos hk
  have w := mul_le_mul (width_bounds hk h).2 m (phys_nn _ _) (by positivity)
  unfold scaleSq
  linarith only [mul_le_mul_of_nonneg_left (seed_size k v) hz.le,
    mul_le_mul_of_nonneg_left (l.trans a) v.le,mul_le_mul_of_nonneg_left w (mul_pos hB v).le]

theorem scale_gain (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (ht : 0 ≤ t)
    (U : ℝ) (hu : 0 ≤ U)
    (e : ∀ (x : Block) (y : ℝ → Block), Differential Wave.Even H10 P S K x y →
      scaleSq S K * physicalSq S K t (y (clock t)) ≤ U * physicalSq S K 0 x)
    (o : ∃ D ≥ 0, All.BlockBound H10 Wave.Even P S K t D ∧ scaleSq S K * D^2 ≤ U) :
    scaleSq S K * gain P S K t^2 ≤ U := by
  have p := scaleSq_pos hs hk
  rw [mul_comm,← le_div_iff₀ p]
  let C := √(U/scaleSq S K)
  have c : 0 ≤ C := Real.sqrt_nonneg _
  have q : C^2 = U/scaleSq S K := Real.sq_sqrt (by positivity)
  obtain ⟨D,hD,d,m⟩ := o
  have b : D ≤ C := le_of_sq_le_sq (by rw [q,le_div_iff₀ p,mul_comm]; exact m) c
  rw [← q]
  refine pow_le_pow_left₀ (norm_nonneg _) (All.gain_of_blocks hp hs hk ht c ?_ (d.mono hD b)) 2
  intro x y h
  rw [q,div_mul_eq_mul_div,le_div_iff₀ p,mul_comm]
  exact e x y h

theorem gain_sq (hp : 0 ≤ P) (ht : 0 < T) (hb : 0 < b) :
    ∃ C ≥ 0, ∃ D ≥ 1, ∃ B ≥ 1, ∀ ε > 0, ∀ᶠ K : ℝ in atTop, ∀ S ≥ 1,
      normalized S K ≤ b → width K^2 ≤ All.sheet S K → ∀ t ∈ Icc 0 T,
      let F := twice P S K t
      let E := C + 2*ε*speed K*t
      scaleSq S K * gain P S K t^2 ≤ B * Real.exp (F+E) ∧
      (D ≤ speed K*t → Real.exp (F-E) ≤ B*(scaleSq S K * gain P S K t^2)) := by
  obtain ⟨C,hC,D,hD,f⟩ := trajectory hp ht hb
  obtain ⟨A,hA,a⟩ := physical_upper
  obtain ⟨B,hB,δ,hδ,b'⟩ := physical_lower hp ht C
  obtain ⟨G,hG,g⟩ := All.odd_inverse hp T
  let H := max A (max B (G^2))
  have la : A ≤ H := le_max_left _ _
  have lb : B ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have lg : G^2 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hH := hA.trans la
  have h0 := one_pos.trans_le hH
  refine ⟨C,hC,D,hD,H,hH,fun ε he => ?_⟩
  filter_upwards [f ε he,sheet_small hb,eventually_gt_atTop 0,
    current_small T (Ioc_mem_nhdsGT (lt_min one_pos hδ) :
      ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioc 0 (min 1 δ))] with K h j hk c
  intro S hS q probe t m
  have hs := one_pos.trans_le hS
  have sk := j S hs q
  have hsk := All.sheet_pos hs hk
  have p := m.1
  have r := speed_pos hk
  have n := le_min_iff.mp (c _ m.2).2
  have f0 : 0 ≤ twice P S K t := by
    have u := (I_strict hp (norm_positive hs hk)).monotone p
    rw [I_zero] at u
    have := W_pos hs
    unfold twice phaseIntegral; positivity
  dsimp only
  let Z := Real.exp (twice P S K t+(C+2*ε*speed K*t))
  have zp : 1 ≤ Z := Real.one_le_exp (by positivity)
  have z := one_pos.trans_le zp
  constructor
  · refine scale_gain hp hs hk p _ (by positivity) (fun x y d => ?_) ?_
    · have u := (h S hs q (sheetPath y) (track_of_block hs hk d) t m).1
      have l := a hs hk m sk n.1 _ Z z u
      rw [path_norm S K p,path_zero d,← physical_initial] at l
      exact l.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right la z.le)
        (All.physical_nn _ _ _ _))
    have w : All.sheet S K ≤ All.cutoff T := sk.trans (by
      unfold All.cutoff; linarith [Real.one_le_exp ht.le])
    refine ⟨G/All.sheet S K,by positivity,g S hS K hk w t m,?_⟩
    refine le_trans ?_ (lg.trans (le_mul_of_one_le_right h0.le zp))
    unfold scaleSq
    field_simp
    exact probe
  intro l
  have y := b' hs hk m n.2 _ (Real.exp_pos (twice P S K t-(C+2*ε*speed K*t)))
    (fun x tx e => (h S hs q x tx t m).2 l e)
  exact y.trans (mul_le_mul_of_nonneg_right lb
    (mul_nonneg (scaleSq_pos hs hk).le (sq_nonneg _)))

end Stagnation.Grow
