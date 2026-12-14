import Mathlib
import Target


open Finset

def usesPrimes (P : Set ℕ) (a : ℕ) : Prop :=
  0 < a ∧ ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P

noncomputable def smoothNth (P : Set ℕ) : ℕ → ℕ := Nat.nth (usesPrimes P)

noncomputable def prefixSmoothLcm (P : Set ℕ) (n : ℕ) : ℕ := (range (n + 1)).lcm (smoothNth P)

theorem primePowerUsesPrimes {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hP : p ∈ P) (k : ℕ) :
    usesPrimes P (p ^ k) := by
  refine ⟨pow_pos hp.pos _, fun q hq hd => ?_⟩
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hd)
  simpa only [he] using hP

theorem infiniteUsesPrimes {P : Set ℕ} (hP : P.Infinite)
    (hp : ∀ p ∈ P, Nat.Prime p) : (Set.ofPred (usesPrimes P)).Infinite := by
  apply hP.mono
  intro p h
  change usesPrimes P p
  simpa only [pow_one] using primePowerUsesPrimes (hp p h) h 1

theorem smoothLcmPos {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    (n : ℕ) : 0 < prefixSmoothLcm P n := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i _
  exact (Nat.nth_mem_of_infinite hP i).1.ne'

theorem smoothLcmDvd (P : Set ℕ) {i j : ℕ} (h : i ≤ j) :
    prefixSmoothLcm P i ∣ prefixSmoothLcm P j :=
  Finset.lcm_mono (range_mono (Nat.succ_le_succ h))

theorem smoothLcmPrimeFactorization {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) :
    (prefixSmoothLcm P n).factorization p = Nat.log p (smoothNth P n) := by
  have hpos := smoothLcmPos hP n
  let k := Nat.log p (smoothNth P n)
  have hlo : p ^ k ≤ smoothNth P n :=
    Nat.pow_log_le_self _ (Nat.nth_mem_of_infinite hP n).1.ne'
  have hhi : smoothNth P n < p ^ (k + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt _
  apply le_antisymm
  · by_contra! h
    let d := prefixSmoothLcm P n
    let g := d / p ^ (d.factorization p - k)
    have hd : p ^ (d.factorization p - k) ∣ d :=
      (hp.pow_dvd_iff_le_factorization hpos.ne').2 (Nat.sub_le _ _)
    have hdecomp : p ^ (d.factorization p - k) * g = d := Nat.mul_div_cancel' hd
    have hg : g ≠ 0 := by
      intro he
      rw [he, mul_zero] at hdecomp
      exact hpos.ne' hdecomp.symm
    have hgfac := congrArg (fun t : ℕ => t.factorization p) hdecomp
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hg, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same] at hgfac
    have hgfac' : g.factorization p = k := by
      change d.factorization p - k + g.factorization p = d.factorization p at hgfac
      change k < d.factorization p at h
      omega
    have hlg : d ∣ g := by
      apply Finset.lcm_dvd
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hai : usesPrimes P (smoothNth P i) := Nat.nth_mem_of_infinite hP i
      have haid : smoothNth P i ∣ d := Finset.dvd_lcm hi
      rw [← Nat.factorization_le_iff_dvd hai.1.ne' hg]
      intro q
      by_cases he : q = p
      · subst q
        rw [hgfac']
        by_contra! hpow
        have hpow' : k + 1 ≤ (smoothNth P i).factorization p := by omega
        exact (not_lt_of_ge
          ((Nat.le_of_dvd hai.1 ((hp.pow_dvd_iff_le_factorization hai.1.ne').2 hpow')).trans
            ((Nat.nth_strictMono hP).monotone hin))) hhi
      · have hfac := congrArg (fun t : ℕ => t.factorization q) hdecomp
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hg, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne he, zero_add] at hfac
        rw [hfac]
        exact ((Nat.factorization_le_iff_dvd hai.1.ne' hpos.ne').2 haid) q
    have hle := ((Nat.factorization_le_iff_dvd hpos.ne' hg).2 hlg) p
    rw [hgfac'] at hle
    exact (not_lt_of_ge hle) h
  · have hs := primePowerUsesPrimes hp hpP k
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := usesPrimes P) hs
    change smoothNth P i = p ^ k at hi
    have hle : i ≤ n := (Nat.nth_strictMono hP).le_iff_le.mp (show smoothNth P i ≤ smoothNth P n by rw [hi]; exact hlo)
    apply (hp.pow_dvd_iff_le_factorization hpos.ne').1
    rw [← hi]
    exact Finset.dvd_lcm (mem_range.mpr (Nat.lt_succ_iff.mpr hle))


theorem smoothLcmAtPrime {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {n : ℕ} (hp : (smoothNth P (n + 1)).Prime) :
    prefixSmoothLcm P (n + 1) = smoothNth P (n + 1) * prefixSmoothLcm P n := by
  let p := smoothNth P (n + 1)
  have hcop : Nat.Coprime p (prefixSmoothLcm P n) := by
    apply (hp.coprime_iff_not_dvd).2
    have hmem : p ∈ P := (Nat.nth_mem_of_infinite hP (n + 1)).2 p hp (dvd_refl _)
    have hlog : Nat.log p (smoothNth P n) = 0 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · rw [pow_zero]
        exact (Nat.nth_mem_of_infinite hP n).1
      · rw [zero_add, pow_one]
        exact Nat.nth_strictMono hP (Nat.lt_succ_self n)
    intro hd
    have hfac := (hp.pow_dvd_iff_le_factorization (smoothLcmPos hP n).ne').1
      (show p ^ 1 ∣ prefixSmoothLcm P n by simpa using hd)
    rw [smoothLcmPrimeFactorization hP hp hmem n, hlog] at hfac
    omega
  unfold prefixSmoothLcm
  rw [range_add_one, Finset.lcm_insert]
  exact hcop.lcm_eq_mul

theorem smoothLcmRelativeBound {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpP : p ∈ P) (hqP : q ∈ P)
    {i j : ℕ} (hij : i ≤ j) :
    (prefixSmoothLcm P i : ℝ) * (smoothNth P j : ℝ)^2 ≤
      (p : ℝ) * q * (smoothNth P i : ℝ)^2 * (prefixSmoothLcm P j : ℝ) := by
  let d := prefixSmoothLcm P j / prefixSmoothLcm P i
  have hd : d * prefixSmoothLcm P i = prefixSmoothLcm P j :=
    Nat.div_mul_cancel (smoothLcmDvd P hij)
  have hDpos := smoothLcmPos hP i
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hd
    exact (smoothLcmPos hP j).ne' hd.symm
  have hexp (r : ℕ) (hr : r.Prime) (hrP : r ∈ P) :
      r ^ (Nat.log r (smoothNth P j) - Nat.log r (smoothNth P i)) ∣ d := by
    apply (hr.pow_dvd_iff_le_factorization hdpos.ne').2
    have hraw := Nat.factorization_div (smoothLcmDvd P hij)
    change (prefixSmoothLcm P j / prefixSmoothLcm P i).factorization =
      (prefixSmoothLcm P j).factorization - (prefixSmoothLcm P i).factorization at hraw
    rw [show d.factorization r =
      (prefixSmoothLcm P j).factorization r - (prefixSmoothLcm P i).factorization r by
        simpa using congrArg (fun f : ℕ →₀ ℕ => f r) hraw,
      smoothLcmPrimeFactorization hP hr hrP j, smoothLcmPrimeFactorization hP hr hrP i]
  let e (r : ℕ) := Nat.log r (smoothNth P j) - Nat.log r (smoothNth P i)
  have hle : p ^ e p * q ^ e q ≤ d :=
    Nat.le_of_dvd hdpos ((Nat.coprime_pow_primes (e p) (e q) hp hq hpq).mul_dvd_of_dvd_of_dvd
      (hexp p hp hpP) (hexp q hq hqP))
  have hrle (r : ℕ) (hr : r.Prime) :
      smoothNth P j ≤ r * smoothNth P i * r ^ e r := by
    have hm : Nat.log r (smoothNth P i) ≤ Nat.log r (smoothNth P j) :=
      Nat.log_mono_right ((Nat.nth_strictMono hP).monotone hij)
    have hid := Nat.pow_log_le_self r (Nat.nth_mem_of_infinite hP i).1.ne'
    calc
      smoothNth P j ≤ r ^ (Nat.log r (smoothNth P j) + 1) :=
        (Nat.lt_pow_succ_log_self hr.one_lt _).le
      _ = r * r ^ Nat.log r (smoothNth P i) * r ^ e r := by
        rw [pow_succ', mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
      _ ≤ r * smoothNth P i * r ^ e r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hid)
  have hNat : (smoothNth P j)^2 ≤ p * q * (smoothNth P i)^2 * d := by
    calc
      (smoothNth P j)^2 ≤ (p * smoothNth P i * p ^ e p) *
          (q * smoothNth P i * q ^ e q) :=
        by rw [sq]; exact Nat.mul_le_mul (hrle p hp) (hrle q hq)
      _ = p * q * (smoothNth P i)^2 * (p ^ e p * q ^ e q) := by ring
      _ ≤ p * q * (smoothNth P i)^2 * d := Nat.mul_le_mul_left _ hle
  have hreal : (smoothNth P j : ℝ)^2 ≤ (p : ℝ) * q * (smoothNth P i : ℝ)^2 * d := by
    exact_mod_cast hNat
  have hdreal : (d : ℝ) * prefixSmoothLcm P i = prefixSmoothLcm P j := by exact_mod_cast hd
  calc
    (prefixSmoothLcm P i : ℝ) * (smoothNth P j : ℝ)^2 ≤
        ↑(prefixSmoothLcm P i) * ((p : ℝ) * q * (smoothNth P i : ℝ)^2 * d) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by rw [← hdreal]; ring

open Finset Filter

private noncomputable def reciprocalHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by intro a b; push_cast; exact mul_inv _ _

theorem summableSmoothReciprocals {P : Set ℕ}
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hsmooth : (Set.ofPred (usesPrimes P)).Infinite)
    (hs : Summable (fun p : P => (p.val : ℝ)⁻¹)) :
    Summable (fun n => (smoothNth P n : ℝ)⁻¹) := by
  classical
  let cap := ∑' p : P, (p.val : ℝ)⁻¹
  apply summable_of_sum_le (c := Real.exp (2 * cap)) (fun n => by positivity)
  intro indices
  let S := indices.biUnion (fun n => (smoothNth P n).primeFactors)
  have hsP (p : ℕ) (hp : p ∈ S) : p ∈ P := by
    obtain ⟨n, _, hpn⟩ := mem_biUnion.mp hp
    have h := Nat.mem_primeFactors.mp hpn
    exact (Nat.nth_mem_of_infinite hsmooth n).2 p h.1 h.2.1
  have hprimeS (p : ℕ) (hp : p ∈ S) : Nat.Prime p := hprime p (hsP p hp)
  have hfact (n : ℕ) (hn : n ∈ indices) : smoothNth P n ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (Nat.nth_mem_of_infinite hsmooth n).1.ne'
    exact fun p hp => mem_biUnion.mpr ⟨n, hn, hp⟩
  have hnorm {p : ℕ} (hp : p.Prime) : ‖reciprocalHom p‖ < 1 := by
    have hreal : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change |(p : ℝ)⁻¹| < 1
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hreal
  have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocalHom) hnorm S).2
  have hfilter : S.filter Nat.Prime = S := filter_true_of_mem hprimeS
  rw [hfilter] at hEuler
  let embed : {n // n ∈ indices} → Nat.factoredNumbers S :=
    fun n => ⟨smoothNth P n, hfact n n.property⟩
  have hembed : Function.Injective embed := by
    intro x y he
    apply Subtype.ext
    exact (Nat.nth_strictMono hsmooth).injective (congrArg Subtype.val he)
  have hsumA : (∑ i ∈ indices, (smoothNth P i : ℝ)⁻¹) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
    let entries := indices.attach.image embed
    have hsums : (∑ i ∈ entries, reciprocalHom (i : ℕ)) ≤ ∑' i : Nat.factoredNumbers S, reciprocalHom ↑i :=
      hEuler.summable.sum_le_tsum _ (fun i _ => by change 0 ≤ (i.val : ℝ)⁻¹; positivity)
    rw [hEuler.tsum_eq] at hsums
    unfold entries at hsums
    rw [sum_image hembed.injOn] at hsums
    change (∑ i ∈ indices.attach, (smoothNth P (i : ℕ) : ℝ)⁻¹) ≤ _ at hsums
    rwa [sum_attach indices (fun i => (smoothNth P i : ℝ)⁻¹)] at hsums
  let pEmbed : {p // p ∈ S} → P := fun p => ⟨p, hsP p p.property⟩
  have hpEmbed : Function.Injective pEmbed := by
    intro x y h
    exact Subtype.ext (congrArg (fun p : P => p.val) h)
  have hsumP : (∑ p ∈ S, (p : ℝ)⁻¹) ≤ cap := by
    have hh := hs.sum_le_tsum (S.attach.image pEmbed) (fun i _ => by positivity)
    rw [sum_image hpEmbed.injOn] at hh
    change (∑ p ∈ S.attach, ((p : ℕ) : ℝ)⁻¹) ≤ cap at hh
    rwa [sum_attach S (fun p => (p : ℝ)⁻¹)] at hh
  refine hsumA.trans ?_
  calc
    (∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹) ≤ ∏ p ∈ S, Real.exp (2 * (p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprimeS p hp).two_le
        have hz : (0 : ℝ) < p := by linarith
        have hsmall : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hp2
        exact inv_nonneg.mpr (by linarith)
      · intro p hp
        let x := (p : ℝ)⁻¹
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprimeS p hp).two_le
        have hx : 0 ≤ x := by dsimp [x]; positivity
        have hsmall : x ≤ 1 / 2 := by
          dsimp [x]
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hp2
        have hd : 0 < 1 - x := by linarith
        have hlin : (1 - x)⁻¹ ≤ 1 + 2*x := by
          rw [← one_div, div_le_iff₀ hd]
          nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2*x by linarith)]
        exact hlin.trans (by simpa only [add_comm] using Real.add_one_le_exp (2*x))
    _ = Real.exp (2 * ∑ p ∈ S, (p : ℝ)⁻¹) := by rw [mul_sum, Real.exp_sum]
    _ ≤ Real.exp (2 * cap) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsumP (by norm_num))

open Finset Filter

theorem smoothLcmRatio {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hrP : r ∈ P) (hsP : s ∈ P)
    {i j : ℕ} (hij : i ≤ j) :
    (prefixSmoothLcm P i : ℝ) * (prefixSmoothLcm P j : ℝ)⁻¹ ≤
      ((r : ℝ) * s * (smoothNth P i : ℝ)^2) * ((smoothNth P j : ℝ)^2)⁻¹ := by
  have hj : (0 : ℝ) < prefixSmoothLcm P j := by exact_mod_cast smoothLcmPos hP j
  have haj : (0 : ℝ) < smoothNth P j := by exact_mod_cast (Nat.nth_mem_of_infinite hP j).1
  simpa only [div_eq_mul_inv] using
    (div_le_div_iff₀ hj (pow_pos haj 2)).2 (smoothLcmRelativeBound hP hr hs hrs hrP hsP hij)

theorem summableSmoothSquares {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite) :
    Summable (fun n => ((smoothNth P n : ℝ)^2)⁻¹) :=
  (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    (Nat.nth_strictMono hP).injective

theorem summableSmoothLcm {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hrP : r ∈ P) (hsP : s ∈ P) :
    Summable (fun n => (prefixSmoothLcm P n : ℝ)⁻¹) := by
  have hD : (0 : ℝ) < prefixSmoothLcm P 0 := by exact_mod_cast smoothLcmPos hP 0
  let C := ((r : ℝ) * s * (smoothNth P 0 : ℝ)^2) / prefixSmoothLcm P 0
  refine Summable.of_nonneg_of_le (g := fun n => (prefixSmoothLcm P n : ℝ)⁻¹)
    (fun _ => by positivity) ?_ ((summableSmoothSquares hP).mul_left C)
  intro n
  have h := smoothLcmRatio hP hr hs hrs hrP hsP (Nat.zero_le n)
  dsimp [C]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hD).2 (by simpa only [mul_comm] using h)

theorem squareTailBound {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {i : ℕ} (hi : 2 ≤ smoothNth P i) :
    (∑' k : ℕ, ((smoothNth P (k + i) : ℝ)^2)⁻¹) ≤ ((smoothNth P i : ℝ) - 1)⁻¹ := by
  let x := (smoothNth P i : ℝ)
  have hx : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hi
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro n
  let f : ℕ → ℝ := fun k => (x + k - 1)⁻¹
  calc
    (∑ k ∈ range n, ((smoothNth P (k + i) : ℝ)^2)⁻¹) ≤
        ∑ k ∈ range n, (f k - f (k+1)) := by
      apply sum_le_sum
      intro k _
      have hk : 0 ≤ (k : ℝ) := by positivity
      have hmono : (k : ℝ) + x ≤ (smoothNth P (k + i) : ℝ) := by
        dsimp [x]
        exact_mod_cast (Nat.nth_strictMono hP).add_le_nat k i
      have hpos : 0 < x + k := by linarith
      have hpos' : 0 < x + k - 1 := by linarith
      have hsq : (x + k)^2 ≤ (smoothNth P (k+i) : ℝ)^2 := by
        gcongr
        linarith
      apply (inv_anti₀ (pow_pos hpos 2) hsq).trans
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      field_simp [hpos.ne', hpos'.ne']
      nlinarith
    _ = f 0 - f n := by
      rw [sum_sub_distrib]
      have h := sum_range_sub f n
      rw [sum_sub_distrib] at h
      linarith
    _ ≤ _ := by
      have hn : 0 ≤ f n := by
        dsimp [f]
        have hn' : (0 : ℝ) ≤ n := by positivity
        exact inv_nonneg.mpr (by linarith)
      have h0 : f 0 = (x - 1)⁻¹ := by simp [f]
      rw [h0]
      linarith

open Filter Finset
open scoped BigOperators Topology

theorem irrationalReciprocalSeriesOfArbitrarilySmallTails
    (D : ℕ → ℕ) (hD : ∀ n, 0 < D n) (hdiv : ∀ i j, i ≤ j → D i ∣ D j)
    (hs : Summable (fun n => 1 / (D n : ℝ)))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, (D n : ℝ) *
      (∑' i : ℕ, 1 / (D (i + (n + 1)) : ℝ)) < ε) :
    Irrational (∑' n : ℕ, 1 / (D n : ℝ)) := by
  rw [irrational_iff_ne_rational]
  intro a b hbn hrat
  let f : ℕ → ℝ := fun n => 1 / (D n : ℝ)
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hbn
  have hbpos : 0 < |(b : ℝ)| := abs_pos.mpr hbr
  obtain ⟨n, hn⟩ := hsmall (|(b : ℝ)|⁻¹) (inv_pos.mpr hbpos)
  let tail : ℝ := ∑' i : ℕ, f (i + (n + 1))
  have hk : |(b : ℝ)| * ((D n : ℝ) * tail) < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hbpos]
    simpa only [tail, f, one_div] using hn
  have htailSum : Summable (fun i : ℕ => f (i + (n + 1))) :=
    (summable_nat_add_iff (n + 1)).2 hs
  have htailPos : 0 < tail := by
    change 0 < ∑' i : ℕ, f (i + (n + 1))
    apply htailSum.tsum_pos (i := 0)
    · intro i
      exact (one_div_pos.mpr (by exact_mod_cast hD (i + (n + 1)))).le
    · exact one_div_pos.mpr (by exact_mod_cast hD (0 + (n + 1)))
  have hbreak : (∑ i ∈ range (n + 1), f i) + tail = ∑' i, f i :=
    hs.sum_add_tsum_nat_add (n + 1)
  have hDreal : 0 < (D n : ℝ) := by exact_mod_cast hD n
  let part : ℤ := ∑ i ∈ range (n + 1), (D n / D i : ℕ)
  have hpart : (D n : ℝ) * (∑ i ∈ range (n + 1), f i) = (part : ℝ) := by
    unfold part
    rw [mul_sum, Int.cast_sum]
    apply sum_congr rfl
    intro i hi
    have hd := hdiv i n (Nat.lt_succ_iff.mp (mem_range.mp hi))
    have hmul := Nat.div_mul_cancel hd
    have hmul' : ((D n / D i : ℕ) : ℝ) * (D i : ℝ) = (D n : ℝ) := by exact_mod_cast hmul
    rw [Int.cast_natCast]
    have hpos : 0 < (D i : ℝ) := by exact_mod_cast hD i
    change (D n : ℝ) * (1 / (D i : ℝ)) = _
    rw [mul_one_div]
    exact (div_eq_iff hpos.ne').2 hmul'.symm
  have htotal : (∑' i : ℕ, f i) * (b : ℝ) = a := (eq_div_iff hbr).1 hrat
  have heq : (b : ℝ) * ((D n : ℝ) * tail) = ((a * D n - b * part : ℤ) : ℝ) := by
    push_cast
    linear_combination (D n : ℝ) * htotal - (b : ℝ) * hpart +
      ((b : ℝ) * (D n : ℝ)) * hbreak
  have hpos : 0 < (D n : ℝ) * tail := mul_pos hDreal htailPos
  have hne : (a * D n - b * part : ℤ) ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at heq
    exact mul_ne_zero hbr hpos.ne' heq
  have hbound : 1 ≤ |(a * D n - b * part : ℤ)| := by
    have hh := abs_pos.mpr hne
    omega
  have hbound' : (1 : ℝ) ≤ |((a * D n - b * part : ℤ) : ℝ)| := by exact_mod_cast hbound
  rw [← heq, abs_mul, abs_of_pos hpos] at hbound'
  exact (not_lt_of_ge hbound') hk

open Filter

noncomputable def primeNthIn (P : Set ℕ) : ℕ → ℕ := Nat.nth (fun p => p ∈ P)

theorem primeNthInStrictMono {P : Set ℕ} (hP : P.Infinite) : StrictMono (primeNthIn P) :=
  Nat.nth_strictMono (p := fun p => p ∈ P) hP

theorem primeNthInMem {P : Set ℕ} (hP : P.Infinite) (n : ℕ) : primeNthIn P n ∈ P :=
  Nat.nth_mem_of_infinite (p := fun p => p ∈ P) hP n

theorem primeNthInSurj {P : Set ℕ} (p : P) : ∃ n, primeNthIn P n = p :=
  Nat.subset_range_nth (p := fun p => p ∈ P) p.property

theorem primeReciprocalsOfGeometricSpacing {P : Set ℕ} (hP : P.Infinite)
    (hprime : ∀ p ∈ P, Nat.Prime p) (c : ℝ) (hc : 1 < c) (N : ℕ)
    (hspace : ∀ n, N ≤ n → c * (primeNthIn P n : ℝ) ≤ primeNthIn P (n + 1)) :
    Summable (fun p : P => (p.val : ℝ)⁻¹) := by
  let e : ℕ ≃ P := Equiv.ofBijective (fun n => ⟨primeNthIn P n, primeNthInMem hP n⟩)
    ⟨fun x y h => (primeNthInStrictMono hP).injective (congrArg Subtype.val h),
      fun p => by obtain ⟨n, hn⟩ := primeNthInSurj p; exact ⟨n, Subtype.ext hn⟩⟩
  apply e.summable_iff.mp
  change Summable (fun n : ℕ => (primeNthIn P n : ℝ)⁻¹)
  apply (summable_nat_add_iff N).mp
  have hc0 : 0 < c := by linarith
  have hpos (n : ℕ) : (0 : ℝ) < primeNthIn P n := by
    exact_mod_cast (hprime _ (primeNthInMem hP n)).pos
  have hgrow (n : ℕ) : (primeNthIn P N : ℝ) * c^n ≤ primeNthIn P (n + N) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      calc
        (primeNthIn P N : ℝ) * c ^ n * c ≤ (primeNthIn P (n + N) : ℝ) * c :=
          mul_le_mul_of_nonneg_right ih hc0.le
        _ ≤ _ := by simpa only [mul_comm, Nat.succ_add] using hspace (n + N) (by omega)
  have hgeom : Summable (fun n : ℕ => (primeNthIn P N : ℝ)⁻¹ * (c⁻¹)^n) := by
    apply Summable.mul_left
    apply summable_geometric_of_lt_one (inv_nonneg.mpr hc0.le)
    exact inv_lt_one_of_one_lt₀ hc
  refine Summable.of_nonneg_of_le (g := fun n : ℕ => (primeNthIn P (n + N) : ℝ)⁻¹)
    (fun _ => by positivity) ?_ hgeom
  intro n
  have H := inv_anti₀ (mul_pos (hpos N) (pow_pos hc0 _)) (hgrow n)
  simpa only [mul_inv, inv_pow, mul_comm] using H

open Finset Filter

noncomputable def lcmTail (P : Set ℕ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (prefixSmoothLcm P (k + n) : ℝ)⁻¹

theorem lcmTailAtPrimeBound {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hrP : r ∈ P) (hsP : s ∈ P)
    (hrecip : Summable (fun n => (smoothNth P n : ℝ)⁻¹))
    {i : ℕ} (hprime : (smoothNth P (i+1)).Prime) :
    (prefixSmoothLcm P i : ℝ) * lcmTail P (i+1) ≤
      (r : ℝ) * s * (∑' k : ℕ, (smoothNth P (k + (i+1)) : ℝ)⁻¹) := by
  let a := smoothNth P
  let D := prefixSmoothLcm P
  have hD (n : ℕ) : (0 : ℝ) < D n := by exact_mod_cast smoothLcmPos hP n
  have ha (n : ℕ) : (0 : ℝ) < a n := by exact_mod_cast (Nat.nth_mem_of_infinite hP n).1
  have heq : (D (i+1) : ℝ) = (a (i+1) : ℝ) * D i := by
    exact_mod_cast smoothLcmAtPrime hP hprime
  have hweight (k : ℕ) : (D i : ℝ) * (D (k + (i+1)) : ℝ)⁻¹ ≤
      ((r : ℝ) * s) * (a (k + (i+1)) : ℝ)⁻¹ := by
    let j := k + (i+1)
    have hratio := smoothLcmRatio hP hr hs hrs hrP hsP (show i+1 ≤ j by dsimp [j]; omega)
    change (D (i+1) : ℝ) * (D j : ℝ)⁻¹ ≤
      ((r : ℝ) * s * (a (i+1) : ℝ)^2) * ((a j : ℝ)^2)⁻¹ at hratio
    rw [heq, mul_assoc, ← div_eq_mul_inv,
      ← div_eq_mul_inv ((r : ℝ) * s * (a (i+1) : ℝ)^2)] at hratio
    have hpoly := (le_div_iff₀ (pow_pos (ha j) 2)).1 hratio
    have hj : (a (i+1) : ℝ) ≤ a j := by
      exact_mod_cast (Nat.nth_strictMono hP).monotone (show i+1 ≤ j by dsimp [j]; omega)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) * s := by positivity
    have hj' := mul_le_mul_of_nonneg_left hj (mul_nonneg hr0 (ha (i+1)).le)
    have hh : ((a (i+1) : ℝ) * a j) * ((D i : ℝ) / D j * a j) ≤
        ((a (i+1) : ℝ) * a j) * ((r : ℝ) * s) := by
      nlinarith only [hj', hpoly]
    have hp := (le_of_mul_le_mul_left hh (mul_pos (ha _) (ha _)))
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact (le_div_iff₀ (ha j)).2 hp
  unfold lcmTail
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hleft := (summable_nat_add_iff (i+1)).2 (summableSmoothLcm hP hr hs hrs hrP hsP)
  have hright := (summable_nat_add_iff (i+1)).2 hrecip
  exact (hleft.mul_left (D i : ℝ)).tsum_le_tsum hweight (hright.mul_left ((r : ℝ) * s))

theorem lcmTailAtClosePrimesBound {P : Set ℕ} (hP : (Set.ofPred (usesPrimes P)).Infinite)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s) (hrP : r ∈ P) (hsP : s ∈ P)
    {i j : ℕ} (hij : i < j)
    (hpi : (smoothNth P (i+1)).Prime) (hpj : (smoothNth P (j+1)).Prime) :
    (prefixSmoothLcm P i : ℝ) * lcmTail P (i+1) ≤
      ((smoothNth P (j+1) : ℝ) - smoothNth P (i+1) + 2 * r * s) /
        (smoothNth P (i+1) : ℝ) := by
  let a := smoothNth P
  let D := prefixSmoothLcm P
  let f : ℕ → ℝ := fun n => (D n : ℝ)⁻¹
  have hD (n : ℕ) : (0 : ℝ) < D n := by exact_mod_cast smoothLcmPos hP n
  have ha (n : ℕ) : (0 : ℝ) < a n := by exact_mod_cast (Nat.nth_mem_of_infinite hP n).1
  have hdiv (u v : ℕ) (huv : u ≤ v) : (D u : ℝ) ≤ D v := by
    exact_mod_cast Nat.le_of_dvd (smoothLcmPos hP v) (smoothLcmDvd P huv)
  have heqi : (D (i+1) : ℝ) = (a (i+1) : ℝ) * D i := by
    exact_mod_cast smoothLcmAtPrime hP hpi
  have heqj : (D (j+1) : ℝ) = (a (j+1) : ℝ) * D j := by
    exact_mod_cast smoothLcmAtPrime hP hpj
  have hmul : ((a (i+1) : ℝ) * a (j+1)) * D i ≤ D (j+1) := by
    rw [heqj, mul_assoc, mul_left_comm, ← heqi]
    exact mul_le_mul_of_nonneg_left (hdiv (i+1) j (by omega)) (ha _).le
  have hsum : Summable (fun k : ℕ => f (k + (i+1))) :=
    (summable_nat_add_iff (i+1)).2 (summableSmoothLcm hP hr hs hrs hrP hsP)
  have hsplit := hsum.sum_add_tsum_nat_add (j-i)
  have haeq (k : ℕ) : (k + (j-i)) + (i+1) = k + (j+1) := by omega
  simp_rw [haeq] at hsplit
  change (∑ k ∈ range (j-i), f (k + (i+1))) + lcmTail P (j+1) = lcmTail P (i+1) at hsplit
  have hfirst : (D i : ℝ) * (∑ k ∈ range (j-i), f (k + (i+1))) ≤
      ((a (j+1) : ℝ) - a (i+1)) / (a (i+1) : ℝ) := by
    rw [mul_sum]
    have hterm (k : ℕ) : (D i : ℝ) * f (k + (i+1)) ≤ (a (i+1) : ℝ)⁻¹ := by
      change (D i : ℝ) * (D (k + (i+1)) : ℝ)⁻¹ ≤ (a (i+1) : ℝ)⁻¹
      rw [← div_eq_mul_inv, ← one_div]
      refine (div_le_div_iff₀ (hD _) (ha _)).2 ?_
      rw [one_mul, mul_comm, ← heqi]
      exact hdiv (i+1) _ (by omega)
    have hcount : (j-i : ℕ) + a (i+1) ≤ a (j+1) := by
      have h := (Nat.nth_strictMono hP).add_le_nat (j-i) (i+1)
      rwa [show j - i + (i + 1) = j + 1 by omega] at h
    have hcount' : ((j-i : ℕ) : ℝ) ≤ (a (j+1) : ℝ) - a (i+1) := by
      have h : ((j-i : ℕ) : ℝ) + (a (i+1) : ℝ) ≤ a (j+1) := by exact_mod_cast hcount
      linarith
    calc
      _ ≤ ∑ k ∈ range (j-i), (a (i+1) : ℝ)⁻¹ := sum_le_sum (fun k _ => hterm k)
      _ = ((j-i : ℕ) : ℝ) * (a (i+1) : ℝ)⁻¹ := by simp
      _ ≤ _ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hcount' (by positivity)
  have hsecond : (D i : ℝ) * lcmTail P (j+1) ≤
      (2 * r * s : ℝ) / (a (i+1) : ℝ) := by
    have hq : (2 : ℝ) ≤ a (j+1) := by exact_mod_cast hpj.two_le
    have htail := squareTailBound hP hpj.two_le
    have hpowtail (k : ℕ) :
        ((a (i+1) : ℝ) * a (j+1)) * ((D i : ℝ) * f (k + (j+1))) ≤
          ((r : ℝ) * s * (a (j+1) : ℝ)^2) * ((a (k + (j+1)) : ℝ)^2)⁻¹ := by
      change _ * ((D i : ℝ) * (D (k + (j+1)) : ℝ)⁻¹) ≤ _
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans
        (smoothLcmRatio hP hr hs hrs hrP hsP (by omega : j+1 ≤ k + (j+1)))
    have hss := (summable_nat_add_iff (j+1)).2 (summableSmoothSquares hP)
    have hf := (summable_nat_add_iff (j+1)).2 (summableSmoothLcm hP hr hs hrs hrP hsP)
    have h := (hf.mul_left (D i : ℝ) |>.mul_left ((a (i+1) : ℝ) * a (j+1))).tsum_le_tsum
      hpowtail (hss.mul_left ((r : ℝ) * s * (a (j+1) : ℝ)^2))
    simp only [tsum_mul_left] at h
    change ((a (i+1) : ℝ) * a (j+1)) * ((D i : ℝ) * lcmTail P (j+1)) ≤ _ at h
    have hprod : 0 ≤ (r : ℝ) * s * (a (j+1) : ℝ)^2 := by positivity
    have hscale := h.trans (mul_le_mul_of_nonneg_left htail hprod)
    have hsmall : (r : ℝ) * s * (a (j+1) : ℝ)^2 * ((a (j+1) : ℝ)-1)⁻¹ ≤
        (2 * r * s : ℝ) * a (j+1) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (show 0 < (a (j+1) : ℝ)-1 by linarith)]
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (r : ℝ)*s*a (j+1) by positivity)
        (show 0 ≤ (a (j+1) : ℝ)-2 by linarith)]
    have hh := hscale.trans hsmall
    apply (le_div_iff₀ (ha _)).2
    apply le_of_mul_le_mul_right _ (ha (j+1))
    nlinarith only [hh]
  rw [← hsplit, mul_add, add_div]
  exact add_le_add hfirst hsecond

open Finset Filter
open scoped Topology

private theorem prime_as_smooth_succ {P : Set ℕ}
    {p : ℕ} (hprime : p.Prime) (hp : p ∈ P) :
    ∃ i, smoothNth P (i+1) = p := by
  classical
  have hp' : p ∈ Set.ofPred (usesPrimes P) := by
    change usesPrimes P p
    simpa using primePowerUsesPrimes hprime hp 1
  obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := usesPrimes P) hp'
  change smoothNth P n = p at hn
  cases n with
  | zero =>
    have hone : usesPrimes P 1 := by
      refine ⟨by decide, fun q hq hd => ?_⟩
      exact False.elim (hq.ne_one (Nat.dvd_one.mp hd))
    have hcount : Nat.count (usesPrimes P) 1 = 0 := by simp [Nat.count_one, usesPrimes]
    have hz : smoothNth P 0 = 1 := by
      change Nat.nth (usesPrimes P) 0 = 1
      rw [← hcount]
      exact Nat.nth_count hone
    exact False.elim (hprime.ne_one (hn.symm.trans hz))
  | succ i => exact ⟨i, hn⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro P hprime hP
  change Irrational (∑' k : ℕ, 1 / (prefixSmoothLcm P k : ℝ))
  let a := smoothNth P
  let D := prefixSmoothLcm P
  let p := primeNthIn P
  have hS := infiniteUsesPrimes hP hprime
  have hp (k : ℕ) : p k ∈ P := primeNthInMem hP k
  have hpp (k : ℕ) : (p k).Prime := hprime _ (hp k)
  have hmono : StrictMono p := primeNthInStrictMono hP
  have hstep (k : ℕ) : ∃ i, a (i+1) = p k := prime_as_smooth_succ (hpp k) (hp k)
  let r := p 0
  let s := p 1
  have hr : r.Prime := hpp 0
  have hs : s.Prime := hpp 1
  have hrs : r ≠ s := (hmono Nat.zero_lt_one).ne
  have hrP : r ∈ P := hp 0
  have hsP : s ∈ P := hp 1
  have hrspos : (0 : ℝ) < (r : ℝ) * s := by
    apply mul_pos <;> exact_mod_cast (show 0 < _ from by first | exact hr.pos | exact hs.pos)
  apply irrationalReciprocalSeriesOfArbitrarilySmallTails D (smoothLcmPos hS)
    (fun _ _ h => smoothLcmDvd P h)
  · simpa only [one_div] using summableSmoothLcm hS hr hs hrs hrP hsP
  · intro ε hε
    suffices hsmall : ∃ n, (D n : ℝ) * lcmTail P (n+1) < ε by
      simpa only [D, lcmTail, one_div] using hsmall
    by_cases hsum : Summable (fun q : P => (q.val : ℝ)⁻¹)
    · have hrecip := summableSmoothReciprocals hprime hS hsum
      have ht := tendsto_sum_nat_add (fun n => (a n : ℝ)⁻¹)
      have he := ((tendsto_order.1 ht).2 (ε / ((r : ℝ)*s)) (div_pos hε hrspos))
      obtain ⟨N, hN⟩ := eventually_atTop.1 he
      obtain ⟨i, hi⟩ := hstep (a N)
      have hlarge : a N ≤ a (i+1) := hi ▸ hmono.id_le (a N)
      have hlarge' : N ≤ i+1 := (Nat.nth_strictMono hS).le_iff_le.mp hlarge
      have hpi : (a (i+1)).Prime := hi ▸ hpp (a N)
      refine ⟨i, (lcmTailAtPrimeBound hS hr hs hrs hrP hsP hrecip hpi).trans_lt ?_⟩
      rw [mul_comm]
      exact (lt_div_iff₀ hrspos).1 (hN (i+1) hlarge')
    · obtain ⟨N, hN⟩ := exists_nat_gt ((4 * r * s : ℝ) / ε)
      have hc : (1 : ℝ) < 1 + ε/2 := by linarith
      have hclose : ∃ k, N ≤ k ∧ (p (k+1) : ℝ) ≤ (1 + ε/2) * p k := by
        by_contra! h
        exact hsum (primeReciprocalsOfGeometricSpacing hP hprime (1+ε/2) hc N
          (fun k hk => (h k hk).le))
      obtain ⟨k, hk, hgap⟩ := hclose
      obtain ⟨i, hi⟩ := hstep k
      obtain ⟨j, hj⟩ := hstep (k+1)
      have hij : i < j := by
        apply Nat.lt_of_succ_lt_succ
        apply (Nat.nth_strictMono hS).lt_iff_lt.mp
        change a (i+1) < a (j+1)
        rw [hi, hj]
        exact hmono (Nat.lt_succ_self k)
      have hpi : (a (i+1)).Prime := hi ▸ hpp k
      have hpj : (a (j+1)).Prime := hj ▸ hpp (k+1)
      refine ⟨i, (lcmTailAtClosePrimesBound hS hr hs hrs hrP hsP hij hpi hpj).trans_lt ?_⟩
      change ((a (j+1) : ℝ) - a (i+1) + 2*r*s) / (a (i+1) : ℝ) < ε
      rw [hi, hj]
      have hpk : (0 : ℝ) < p k := by exact_mod_cast (hpp k).pos
      have hlarge : (N : ℝ) ≤ p k := by exact_mod_cast hk.trans (hmono.id_le k)
      have hsmall := (div_lt_iff₀ hε).1 (hN.trans_le hlarge)
      apply (div_lt_iff₀ hpk).2
      nlinarith only [hgap, hsmall]
