import LeanHamiltonJacobiDerivation.RotatingSlowLinks

/-!
# Neighbor control for action-balanced matter occupation

The fifth-power χ restoring response is evaluated on the proved χ band.
Its local variation must be bounded before the occupied matter clock can be
treated as slowly varying.
-/

namespace LeanHamiltonJacobi

open Stage1Native Stage1Native.SharedAction

noncomputable section

/-- Elementary fifth-power link estimate on the range of the exact χ
restoring displacement `361 - f²`. -/
theorem fifth_power_link_bound (x y : ℝ)
    (hx0 : 0 ≤ x) (hx37 : x ≤ 37)
    (hy0 : 0 ≤ y) (hy37 : y ≤ 37) :
    |x ^ 5 - y ^ 5| ≤ 5 * 37 ^ 4 * |x - y| := by
  have hfactor : x ^ 5 - y ^ 5 =
      (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
        x * y ^ 3 + y ^ 4) := by ring
  have hnonneg : 0 ≤ x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4 := by positivity
  have hx4 : x ^ 4 ≤ 37 ^ 4 := pow_le_pow_left₀ hx0 hx37 4
  have hy4 : y ^ 4 ≤ 37 ^ 4 := pow_le_pow_left₀ hy0 hy37 4
  have hx3y : x ^ 3 * y ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 ^ 3 * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx37 3) hy0
      _ ≤ 37 ^ 3 * 37 := mul_le_mul_of_nonneg_left hy37 (by positivity)
      _ = 37 ^ 4 := by ring
  have hx2y2 : x ^ 2 * y ^ 2 ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 ^ 2 * y ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx37 2)
          (by positivity)
      _ ≤ 37 ^ 2 * 37 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy37 2)
          (by positivity)
      _ = 37 ^ 4 := by ring
  have hxy3 : x * y ^ 3 ≤ 37 ^ 4 := by
    calc
      _ ≤ 37 * y ^ 3 := mul_le_mul_of_nonneg_right hx37 (by positivity)
      _ ≤ 37 * 37 ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy37 3)
          (by positivity)
      _ = 37 ^ 4 := by ring
  have hsum : x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4 ≤ 5 * 37 ^ 4 := by
    nlinarith
  rw [hfactor, abs_mul, abs_of_nonneg hnonneg]
  calc
    |x - y| * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 +
      x * y ^ 3 + y ^ 4) ≤
        |x - y| * (5 * 37 ^ 4) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 5 * 37 ^ 4 * |x - y| := by ring

/-- The fifth-power argument at adjacent sites changes at most at the native
inverse profile scale. -/
theorem slow_cosine_displacement_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |(361 - slowCosineProfile R i ^ 2) -
      (361 - slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2)| ≤
        19 / (2 * R) := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := slow_cosine_band R i
  obtain ⟨hjlo, hjhi⟩ := slow_cosine_band R j
  have hsum : 0 ≤ slowCosineProfile R j + slowCosineProfile R i := by
    linarith
  have hsumhi : slowCosineProfile R j + slowCosineProfile R i ≤ 38 := by
    linarith
  have heq : (361 - slowCosineProfile R i ^ 2) -
      (361 - slowCosineProfile R j ^ 2) =
      (slowCosineProfile R j - slowCosineProfile R i) *
        (slowCosineProfile R j + slowCosineProfile R i) := by ring
  rw [heq, abs_mul, abs_of_nonneg hsum]
  calc
    |slowCosineProfile R j - slowCosineProfile R i| *
        (slowCosineProfile R j + slowCosineProfile R i) ≤
      |slowCosineProfile R i - slowCosineProfile R j| * 38 := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left hsumhi (abs_nonneg _)
    _ ≤ (1 / (4 * R)) * 38 :=
      mul_le_mul_of_nonneg_right
        (slow_cosine_neighbor_bound R hR i d) (by norm_num)
    _ = 19 / (2 * R) := by ring

/-- The actual fifth-power restoring contribution varies slowly across an
edge of the action-balanced occupied family, without freezing its value. -/
theorem slow_cosine_well_link (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |3 * (361 - slowCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2) ^ 5 /
        19 ^ 8| ≤ 1 / R := by
  let j := infiniteGeometry.neighbor i d
  obtain ⟨hilo, hihi⟩ := slow_cosine_band R i
  obtain ⟨hjlo, hjhi⟩ := slow_cosine_band R j
  have hix0 : 0 ≤ 361 - slowCosineProfile R i ^ 2 := by nlinarith
  have hix37 : 361 - slowCosineProfile R i ^ 2 ≤ 37 := by nlinarith
  have hjx0 : 0 ≤ 361 - slowCosineProfile R j ^ 2 := by nlinarith
  have hjx37 : 361 - slowCosineProfile R j ^ 2 ≤ 37 := by nlinarith
  have hp := fifth_power_link_bound
    (361 - slowCosineProfile R i ^ 2)
    (361 - slowCosineProfile R j ^ 2)
    hix0 hix37 hjx0 hjx37
  have hd := slow_cosine_displacement_link R hR i d
  have hRpos : 0 < R := by linarith
  have hc : 3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2) ≤ 1 := by
    norm_num
  have heq : 3 * (361 - slowCosineProfile R i ^ 2) ^ 5 / 19 ^ 8 -
      3 * (361 - slowCosineProfile R j ^ 2) ^ 5 / 19 ^ 8 =
      (3 / (19 : ℝ) ^ 8) *
        ((361 - slowCosineProfile R i ^ 2) ^ 5 -
          (361 - slowCosineProfile R j ^ 2) ^ 5) := by ring
  rw [heq, abs_mul, abs_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 3 / 19 ^ 8)]
  calc
    (3 / (19 : ℝ) ^ 8) *
        |(361 - slowCosineProfile R i ^ 2) ^ 5 -
          (361 - slowCosineProfile R j ^ 2) ^ 5| ≤
      (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 *
          |(361 - slowCosineProfile R i ^ 2) -
            (361 - slowCosineProfile R j ^ 2)|) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
    _ ≤ (3 / (19 : ℝ) ^ 8) *
        (5 * 37 ^ 4 * (19 / (2 * R))) := by
      gcongr
    _ = (3 / (19 : ℝ) ^ 8 * (5 * 37 ^ 4) * (19 / 2)) / R := by ring
    _ ≤ 1 / R := div_le_div_of_nonneg_right hc hRpos.le

/-- Matter occupation is calculated by the exact χ balance, and both of
its varying terms have a native inverse-scale neighbor bound. -/
theorem slow_cosine_population_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |supportedPopulation 100 (slowCosineProfile R) i -
      supportedPopulation 100 (slowCosineProfile R)
        (infiniteGeometry.neighbor i d)| ≤ 3 / R := by
  let j := infiniteGeometry.neighbor i d
  let A (k : Site) : ℝ :=
    3 * (361 - slowCosineProfile R k ^ 2) ^ 5 / 19 ^ 8
  let B (k : Site) : ℝ :=
    12 * radialLaplacian infiniteGeometry (slowCosineProfile R) k /
      slowCosineProfile R k
  have hform (k : Site) :
      supportedPopulation 100 (slowCosineProfile R) k =
        100 + A k - B k := by
    dsimp [supportedPopulation, A, B]
    ring
  have hA : |A i - A j| ≤ 1 / R :=
    slow_cosine_well_link R hR i d
  have hBi : |B i| ≤ 1 / R :=
    slow_cosine_population_radial_correction R hR i
  have hBj : |B j| ≤ 1 / R :=
    slow_cosine_population_radial_correction R hR j
  have hB : |B i - B j| ≤ 2 / R := by
    calc
      _ ≤ |B i| + |B j| := by
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (B i) (0 : ℝ) (B j))
      _ ≤ 1 / R + 1 / R := add_le_add hBi hBj
      _ = 2 / R := by ring
  rw [hform i, hform j]
  have heq : (100 + A i - B i) - (100 + A j - B j) =
      (A i - A j) - (B i - B j) := by ring
  rw [heq]
  calc
    _ ≤ |A i - A j| + |B i - B j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (A i - A j) (0 : ℝ) (B i - B j))
    _ ≤ 1 / R + 2 / R := add_le_add hA hB
    _ = 3 / R := by ring

/-- The exact occupied matter clock rate, rather than a supplied optical
coefficient, varies by at most the native inverse profile scale per C19 link. -/
theorem slow_cosine_matter_rate_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |(slowCosineProfile R i ^ 2 +
        supportedPopulation 100 (slowCosineProfile R) i) -
      (slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2 +
        supportedPopulation 100 (slowCosineProfile R)
          (infiniteGeometry.neighbor i d))| ≤ 25 / (2 * R) := by
  let j := infiniteGeometry.neighbor i d
  let fi := slowCosineProfile R i
  let fj := slowCosineProfile R j
  let qi := supportedPopulation 100 (slowCosineProfile R) i
  let qj := supportedPopulation 100 (slowCosineProfile R) j
  have hRpos : 0 < R := by linarith
  have hflo : 0 ≤ fi := by dsimp [fi]; linarith [(slow_cosine_band R i).1]
  have hjlo : 0 ≤ fj := by dsimp [fj]; linarith [(slow_cosine_band R j).1]
  have hsum : |fi + fj| ≤ 38 := by
    rw [abs_of_nonneg (add_nonneg hflo hjlo)]
    dsimp [fi, fj]
    linarith [(slow_cosine_band R i).2, (slow_cosine_band R j).2]
  have hlink : |fi - fj| ≤ 1 / (4 * R) :=
    slow_cosine_neighbor_bound R hR i d
  have hsq : |fi ^ 2 - fj ^ 2| ≤ 19 / (2 * R) := by
    rw [show fi ^ 2 - fj ^ 2 = (fi - fj) * (fi + fj) by ring, abs_mul]
    calc
      |fi - fj| * |fi + fj| ≤ (1 / (4 * R)) * |fi + fj| :=
        mul_le_mul_of_nonneg_right hlink (abs_nonneg _)
      _ ≤ (1 / (4 * R)) * 38 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 19 / (2 * R) := by ring
  have hq : |qi - qj| ≤ 3 / R :=
    slow_cosine_population_neighbor_bound R hR i d
  change |(fi ^ 2 + qi) - (fj ^ 2 + qj)| ≤ 25 / (2 * R)
  have heq : (fi ^ 2 + qi) - (fj ^ 2 + qj) =
      (fi ^ 2 - fj ^ 2) + (qi - qj) := by ring
  rw [heq]
  calc
    _ ≤ |fi ^ 2 - fj ^ 2| + |qi - qj| := abs_add_le _ _
    _ ≤ 19 / (2 * R) + 3 / R := add_le_add hsq hq
    _ = 25 / (2 * R) := by ring

private theorem sqrt_link_le_original_link {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsa : 1 ≤ Real.sqrt a := by
    simpa using Real.sqrt_le_sqrt ha
  have hsb : 1 ≤ Real.sqrt b := by
    simpa using Real.sqrt_le_sqrt hb
  have hsqA := Real.sq_sqrt ha0
  have hsqB := Real.sq_sqrt hb0
  rcases le_total (Real.sqrt a) (Real.sqrt b) with hle | hle
  · have hab : a ≤ b := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle),
      abs_of_nonpos (sub_nonpos.mpr hab)]
    have hmul :
        (Real.sqrt b - Real.sqrt a) * 1 ≤
          (Real.sqrt b - Real.sqrt a) *
            (Real.sqrt b + Real.sqrt a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have hab : b ≤ a := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    have hmul :
        (Real.sqrt a - Real.sqrt b) * 1 ≤
          (Real.sqrt a - Real.sqrt b) *
            (Real.sqrt a + Real.sqrt b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

/-- The exact matter carrier's square-root occupation varies on the same
scale as its action-balanced occupation, with no independent amplitude input. -/
theorem slow_cosine_matter_amplitude_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    |Real.sqrt (supportedPopulation 100 (slowCosineProfile R) i) -
      Real.sqrt (supportedPopulation 100 (slowCosineProfile R)
        (infiniteGeometry.neighbor i d))| ≤ 3 / R := by
  have hi := (supported_population_bounds (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR) i).1
  have hj := (supported_population_bounds (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR)
      (infiniteGeometry.neighbor i d)).1
  exact (sqrt_link_le_original_link (by linarith [hi])
    (by linarith [hj])).trans
      (slow_cosine_population_neighbor_bound R hR i d)

private theorem centered_rate_lower_on_occupied_band (k : ℝ)
    (hklo : 421 ≤ k) (hkhi : k ≤ 465) :
    1 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) k := by
  have hprod : 0 ≤ k * (465 - k) :=
    mul_nonneg (by linarith) (by linarith)
  have hform : Stage1Native.V2.centeredPhaseRateSq (1 / 19) k =
      k * (1 - k / 1444) := by
    unfold Stage1Native.V2.centeredPhaseRateSq
    ring
  rw [hform]
  nlinarith

private theorem centered_rate_link_on_occupied_band (k l : ℝ)
    (hklo : 421 ≤ k) (hkhi : k ≤ 465)
    (hllo : 421 ≤ l) (hlhi : l ≤ 465) :
    |Stage1Native.V2.centeredPhaseRateSq (1 / 19) k -
      Stage1Native.V2.centeredPhaseRateSq (1 / 19) l| ≤ |k - l| := by
  have heq :
      Stage1Native.V2.centeredPhaseRateSq (1 / 19) k -
        Stage1Native.V2.centeredPhaseRateSq (1 / 19) l =
        (k - l) * (1 - (k + l) / 1444) := by
    unfold Stage1Native.V2.centeredPhaseRateSq
    ring
  have hfac0 : 0 ≤ 1 - (k + l) / 1444 := by
    nlinarith
  have hfac1 : 1 - (k + l) / 1444 ≤ 1 := by
    nlinarith
  rw [heq, abs_mul, abs_of_nonneg hfac0]
  calc
    |k - l| * (1 - (k + l) / 1444) ≤ |k - l| * 1 :=
      mul_le_mul_of_nonneg_left hfac1 (abs_nonneg _)
    _ = |k - l| := by ring

/-- One native complex phase step is Lipschitz on the entire rate band
selected by the exact occupied cosine profile. The constant is deliberately
coarse; no continuum propagation claim follows from this local estimate. -/
theorem native_phase_step_link_on_occupied_band (k l : ℝ)
    (hklo : 421 ≤ k) (hkhi : k ≤ 465)
    (hllo : 421 ≤ l) (hlhi : l ≤ 465) :
    ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) k -
      Stage1Native.V2.harmonicPhaseStep (1 / 19) l‖ ≤ 2 * |k - l| := by
  let rk := Stage1Native.V2.centeredPhaseRateSq (1 / 19) k
  let rl := Stage1Native.V2.centeredPhaseRateSq (1 / 19) l
  have hrk : 1 ≤ rk := centered_rate_lower_on_occupied_band k hklo hkhi
  have hrl : 1 ≤ rl := centered_rate_lower_on_occupied_band l hllo hlhi
  have hrate : |rk - rl| ≤ |k - l| :=
    centered_rate_link_on_occupied_band k l hklo hkhi hllo hlhi
  have hre :
      (Stage1Native.V2.harmonicPhaseStep (1 / 19) k -
        Stage1Native.V2.harmonicPhaseStep (1 / 19) l).re =
        -(k - l) / 722 := by
    simp [Stage1Native.V2.harmonicPhaseStep]
    ring
  have him :
      (Stage1Native.V2.harmonicPhaseStep (1 / 19) k -
        Stage1Native.V2.harmonicPhaseStep (1 / 19) l).im =
        (Real.sqrt rk - Real.sqrt rl) / 19 := by
    simp [Stage1Native.V2.harmonicPhaseStep, rk, rl]
    ring
  have hreal : |-(k - l) / 722| ≤ |k - l| := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 722)]
    nlinarith [abs_nonneg (k - l)]
  have himag : |(Real.sqrt rk - Real.sqrt rl) / 19| ≤ |k - l| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 19)]
    have hs := sqrt_link_le_original_link hrk hrl
    nlinarith [abs_nonneg (rk - rl), abs_nonneg (k - l)]
  calc
    _ ≤ |(Stage1Native.V2.harmonicPhaseStep (1 / 19) k -
          Stage1Native.V2.harmonicPhaseStep (1 / 19) l).re| +
        |(Stage1Native.V2.harmonicPhaseStep (1 / 19) k -
          Stage1Native.V2.harmonicPhaseStep (1 / 19) l).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |-(k - l) / 722| +
        |(Real.sqrt rk - Real.sqrt rl) / 19| := by rw [hre, him]
    _ ≤ |k - l| + |k - l| := add_le_add hreal himag
    _ = 2 * |k - l| := by ring

/-- Adjacent action-selected matter clocks have controlled complex one-step
phase variation on the exact live occupied cosine family. -/
theorem slow_cosine_matter_phase_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (i : Site) (d : C19Neighbor) :
    ‖Stage1Native.V2.harmonicPhaseStep (1 / 19)
        (slowCosineProfile R i ^ 2 +
          supportedPopulation 100 (slowCosineProfile R) i) -
      Stage1Native.V2.harmonicPhaseStep (1 / 19)
        (slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2 +
          supportedPopulation 100 (slowCosineProfile R)
            (infiniteGeometry.neighbor i d))‖ ≤ 25 / R := by
  let j := infiniteGeometry.neighbor i d
  let k (x : Site) := slowCosineProfile R x ^ 2 +
    supportedPopulation 100 (slowCosineProfile R) x
  have hband (x : Site) : 421 ≤ k x ∧ k x ≤ 465 := by
    obtain ⟨flo, fhi⟩ := slow_cosine_band R x
    obtain ⟨qlo, qhi⟩ := supported_population_bounds
      (slowCosineProfile R) (slow_cosine_band R)
      (slow_cosine_radial_bound R hR) x
    dsimp [k]
    constructor <;> nlinarith
  have hrate : |k i - k j| ≤ 25 / (2 * R) :=
    slow_cosine_matter_rate_neighbor_bound R hR i d
  change ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
    Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ ≤ 25 / R
  calc
    _ ≤ 2 * |k i - k j| := native_phase_step_link_on_occupied_band
      (k i) (k j) (hband i).1 (hband i).2 (hband j).1 (hband j).2
    _ ≤ 2 * (25 / (2 * R)) :=
      mul_le_mul_of_nonneg_left hrate (by norm_num)
    _ = 25 / R := by ring

/-- At a fixed native tick the exact occupied matter carrier has a
quantitative C19 link bound. Its time growth is explicit, so this theorem
does not silently turn a finite-tick result into a long-time phase law. -/
theorem slow_cosine_live_matter_neighbor_bound (R : ℝ) (hR : 1 ≤ R)
    (n : ℕ) (i : Site) (d : C19Neighbor) :
    ‖Stage1Native.V2.clockAmplitude
        (supportedPopulation 100 (slowCosineProfile R) i) (1 / 19)
        (slowCosineProfile R i ^ 2 +
          supportedPopulation 100 (slowCosineProfile R) i) n -
      Stage1Native.V2.clockAmplitude
        (supportedPopulation 100 (slowCosineProfile R)
          (infiniteGeometry.neighbor i d)) (1 / 19)
        (slowCosineProfile R (infiniteGeometry.neighbor i d) ^ 2 +
          supportedPopulation 100 (slowCosineProfile R)
            (infiniteGeometry.neighbor i d)) n‖ ≤
      (275 * (n : ℝ) + 3) / R := by
  let j := infiniteGeometry.neighbor i d
  let q (x : Site) := supportedPopulation 100 (slowCosineProfile R) x
  let k (x : Site) := slowCosineProfile R x ^ 2 + q x
  have hsafe := supported_population_safe_band (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR)
  have hki : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) (k i) :=
    hsafe.2.2 i
  have hkj : 0 ≤ Stage1Native.V2.centeredPhaseRateSq (1 / 19) (k j) :=
    hsafe.2.2 j
  have hqhi := (supported_population_bounds (slowCosineProfile R)
    (slow_cosine_band R) (slow_cosine_radial_bound R hR) i).2
  have hsqrt : Real.sqrt (q i) ≤ 11 := by
    have hq0 : 0 ≤ q i := hsafe.1 i
    have hsq := Real.sq_sqrt hq0
    nlinarith [Real.sqrt_nonneg (q i)]
  have hphase :
      ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
        Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ ≤ 25 / R :=
    slow_cosine_matter_phase_neighbor_bound R hR i d
  have hamp : |Real.sqrt (q i) - Real.sqrt (q j)| ≤ 3 / R :=
    slow_cosine_matter_amplitude_neighbor_bound R hR i d
  have hcarrier := native_matter_clock_link (q i) (q j) (1 / 19)
    (k i) (k j) n hki hkj
  change ‖Stage1Native.V2.clockAmplitude (q i) (1 / 19) (k i) n -
    Stage1Native.V2.clockAmplitude (q j) (1 / 19) (k j) n‖ ≤
      (275 * (n : ℝ) + 3) / R
  calc
    _ ≤ (n : ℝ) * Real.sqrt (q i) *
          ‖Stage1Native.V2.harmonicPhaseStep (1 / 19) (k i) -
            Stage1Native.V2.harmonicPhaseStep (1 / 19) (k j)‖ +
          |Real.sqrt (q i) - Real.sqrt (q j)| := hcarrier
    _ ≤ (n : ℝ) * 11 * (25 / R) + 3 / R := by
      have hRpos : 0 < R := by linarith
      gcongr <;> first | assumption | positivity
    _ = (275 * (n : ℝ) + 3) / R := by ring

end
end LeanHamiltonJacobi
