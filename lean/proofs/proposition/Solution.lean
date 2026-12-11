import Target

open HahnSeries

private theorem order_zpow_rat {x : LaurentSeries ℚ} (hx : x ≠ 0) (e : ℤ) :
    (x ^ e).order = e * x.order := by
  cases e with
  | ofNat m => simp
  | negSucc m =>
    rw [zpow_negSucc]
    have hinv (y : LaurentSeries ℚ) (hy : y ≠ 0) : y⁻¹.order = -y.order := by
      have h := order_mul hy (inv_ne_zero hy)
      rw [mul_inv_cancel₀ hy, order_one] at h
      omega
    rw [hinv _ (pow_ne_zero _ hx), order_pow]
    simp [Int.negSucc_eq, add_mul]

private theorem x_ne (j : ℤ) : a391810_x j ≠ 0 :=
  single_ne_zero one_ne_zero

private theorem order_x (j : ℤ) : (a391810_x j).order = j :=
  order_single one_ne_zero

private theorem order_one_sub_x_of_pos {j : ℤ} (hj : 0 < j) :
    (1 - a391810_x j).order = 0 ∧ (1 - a391810_x j).leadingCoeff = 1 := by
  have h : (1 : LaurentSeries ℚ).orderTop < (a391810_x j).orderTop := by
    simpa [a391810_x, orderTop_one, orderTop_single] using hj
  have hcoeff := leadingCoeff_sub h
  rw [leadingCoeff_one] at hcoeff
  have hne : 1 - a391810_x j ≠ 0 := leadingCoeff_ne_zero.mp (hcoeff.trans_ne one_ne_zero)
  refine ⟨?_, hcoeff⟩
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hne, orderTop_sub h, orderTop_one]
  rfl

private theorem order_one_sub_x_of_neg {j : ℤ} (hj : j < 0) :
    (1 - a391810_x j).order = j ∧ (1 - a391810_x j).leadingCoeff = -1 := by
  have h : (a391810_x j).orderTop < (1 : LaurentSeries ℚ).orderTop := by
    simpa [a391810_x, orderTop_one, orderTop_single] using hj
  have hcoeff := leadingCoeff_sub h
  have hxCoeff : (a391810_x j).leadingCoeff = 1 := leadingCoeff_of_single
  rw [hxCoeff] at hcoeff
  have hneg : 1 - a391810_x j = -(a391810_x j - 1) := by ring
  rw [hneg, leadingCoeff_neg, hcoeff]
  have hne : -(a391810_x j - 1) ≠ 0 := by
    apply leadingCoeff_ne_zero.mp
    rw [leadingCoeff_neg, hcoeff]
    norm_num
  refine ⟨?_, rfl⟩
  apply WithTop.coe_injective
  rw [order_eq_orderTop_of_ne_zero hne, orderTop_neg, orderTop_sub h, a391810_x,
    orderTop_single one_ne_zero]

private theorem coeff_zero_pos {n k : ℕ} {j : ℤ} (hj : 0 < j) :
    (a391810_summand n j).coeff (-(k : ℤ)) = 0 := by
  obtain ⟨ho, hc⟩ := order_one_sub_x_of_pos hj
  have hn : 1 - a391810_x j ≠ 0 := leadingCoeff_ne_zero.mp (hc.trans_ne one_ne_zero)
  apply coeff_eq_zero_of_lt_order
  rw [a391810_summand, order_mul (x_ne j) (zpow_ne_zero _ hn), order_x, order_zpow_rat hn, ho]
  simp
  omega

private theorem order_summand_neg (n : ℕ) {j : ℤ} (hj : j < 0) :
    (a391810_summand n j).order = j * ((n : ℤ) + j + 1) := by
  obtain ⟨ho, hc⟩ := order_one_sub_x_of_neg hj
  have hn : 1 - a391810_x j ≠ 0 := leadingCoeff_ne_zero.mp (hc.trans_ne (by norm_num))
  rw [a391810_summand, order_mul (x_ne j) (zpow_ne_zero _ hn), order_x, order_zpow_rat hn, ho]
  ring

private theorem coeff_zero_below_boundary {n k : ℕ} {j : ℤ} (hj : j < -(n : ℤ) - 1) :
    (a391810_summand n j).coeff (-(k : ℤ)) = 0 := by
  apply coeff_eq_zero_of_lt_order
  rw [order_summand_neg n (by omega)]
  exact lt_of_le_of_lt (by omega) (mul_pos_of_neg_of_neg (by omega) (by omega))

private theorem coeff_zero_at_zero (n k : ℕ) (hn : 0 < n) :
    (a391810_summand n 0).coeff (-(k : ℤ)) = 0 := by
  have hx : a391810_x 0 = 1 := rfl
  rw [a391810_summand, hx, sub_self, add_zero,
    zpow_natCast, zero_pow hn.ne', mul_zero, coeff_zero]

private theorem coeff_at_boundary (n k : ℕ) :
    (a391810_summand n (-(n : ℤ) - 1)).coeff (-(k : ℤ)) =
      if k = 0 then -1 else 0 := by
  let j : ℤ := -(n : ℤ) - 1
  change (a391810_summand n j).coeff (-(k : ℤ)) = _
  have hj : j < 0 := by dsimp [j]; omega
  have horder : (a391810_summand n j).order = 0 := by
    rw [order_summand_neg n hj, show (n : ℤ) + j + 1 = 0 by dsimp [j]; omega, mul_zero]
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, neg_zero, ite_true]
    rw [← horder, ← leadingCoeff_eq, a391810_summand, leadingCoeff_mul,
      a391810_x, leadingCoeff_of_single, one_mul]
    have hp : (n : ℤ) + j = -1 := by dsimp [j]; omega
    rw [hp, zpow_neg_one]
    generalize hy : 1 - (single j 1 : LaurentSeries ℚ) = y
    have hc := (order_one_sub_x_of_neg hj).2
    rw [a391810_x, hy] at hc
    have hne : y ≠ 0 := leadingCoeff_ne_zero.mp (hc.trans_ne (by norm_num))
    have h := leadingCoeff_mul y y⁻¹
    rw [mul_inv_cancel₀ hne, leadingCoeff_one, hc] at h
    linarith
  · rw [ite_eq_right hk]
    exact coeff_eq_zero_of_lt_order (by rw [horder]; omega)

private theorem coeff_polynomial (j g : ℤ) (m : ℕ) :
    (a391810_x j * (1 - a391810_x j) ^ m).coeff g =
      ∑ i ∈ Finset.range (m + 1),
        if g = ((i : ℤ) + 1) * j then (-1 : ℚ) ^ i * (m.choose i : ℚ) else 0 := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, a391810_x, ← single_neg, single_pow, single_mul_single,
    one_mul, ← single_zero_natCast (Γ := ℤ) (R := ℚ) (m.choose i), add_zero,
    nsmul_eq_mul]
  rw [show j + (i : ℤ) * j = ((i : ℤ) + 1) * j by ring, coeff_single]
  split <;> simp_all

private theorem coeff_interior (n k : ℕ) {j : ℤ} (hj : j < 0) (hnj : -(n : ℤ) ≤ j) :
    (a391810_summand n j).coeff (-(k : ℤ)) =
      ∑ i ∈ Finset.range k,
        if -(k : ℤ) = ((i : ℤ) + 1) * j then
          (-1 : ℚ) ^ i * (((n : ℤ) + j).toNat.choose i : ℚ) else 0 := by
  let m := ((n : ℤ) + j).toNat
  have hm : (m : ℤ) = (n : ℤ) + j := Int.toNat_of_nonneg (by omega)
  rw [a391810_summand, ← hm, zpow_natCast, coeff_polynomial]
  let f (i : ℕ) := if -(k : ℤ) = ((i : ℤ) + 1) * j then
    (-1 : ℚ) ^ i * (m.choose i : ℚ) else 0
  change ∑ i ∈ Finset.range (m + 1), f i = ∑ i ∈ Finset.range k, f i
  calc
    _ = ∑ i ∈ Finset.range (max (m + 1) k), f i := by
      apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
      intro i _ hi
      have hmi : m < i := by simpa using hi
      simp [f, Nat.choose_eq_zero_of_lt hmi]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
      intro i _ hi
      have hki : k ≤ i := by simpa using hi
      have hi' : (k : ℤ) ≤ i := by exact_mod_cast hki
      have hn : -(k : ℤ) ≠ ((i : ℤ) + 1) * j := by
        have hbound := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega)
          (show 0 ≤ (i : ℤ) + 1 by omega)
        omega
      simp [f, hn]

private theorem column_zero (n : ℕ) (hn : 1 ≤ n) : a391810_T n 0 = -1 := by
  classical
  rw [a391810_T, finsum_eq_sum_of_support_subset
    (s := {-(n : ℤ) - 1}) (fun j => (a391810_summand n j).coeff (-(↑(0 : ℕ) : ℤ)))]
  · simpa using coeff_at_boundary n 0
  · intro j hj
    simp only [Function.mem_support] at hj
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hne
    apply hj
    by_cases hpos : 0 < j
    · exact coeff_zero_pos (k := 0) hpos
    by_cases hz : j = 0
    · subst j
      exact coeff_zero_at_zero n 0 (by omega)
    by_cases hlo : j < -(n : ℤ) - 1
    · exact coeff_zero_below_boundary (k := 0) hlo
    have hc := coeff_interior n 0 (j := j) (by omega) (by omega)
    simpa using hc

private theorem columns_small (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    a391810_T n k =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (-1), ∑ i ∈ Finset.range k,
        if -(k : ℤ) = ((i : ℤ) + 1) * j then
          (-1 : ℚ) ^ i * (((n : ℤ) + j).toNat.choose i : ℚ) else 0 := by
  classical
  rw [a391810_T, finsum_eq_sum_of_support_subset
    (s := Finset.Icc (-(k : ℤ)) (-1)) (fun j => (a391810_summand n j).coeff (-(k : ℤ)))]
  · apply Finset.sum_congr rfl
    intro j hj
    have mem := Finset.mem_Icc.mp hj
    exact coeff_interior n k (by omega) (by omega)
  · intro j hj
    simp only [Function.mem_support] at hj
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_contra hne
    apply hj
    by_cases hpos : 0 < j
    · exact coeff_zero_pos hpos
    by_cases hz : j = 0
    · subst j
      exact coeff_zero_at_zero n k (by omega)
    by_cases hlo : j < -(n : ℤ) - 1
    · exact coeff_zero_below_boundary hlo
    by_cases hb : j = -(n : ℤ) - 1
    · rw [hb, coeff_at_boundary, ite_eq_right (by omega)]
    rw [coeff_interior n k (by omega) (by omega)]
    apply Finset.sum_eq_zero
    intro i _
    have hn : -(k : ℤ) ≠ ((i : ℤ) + 1) * j := by
      have hbound := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ (i : ℤ) + 1 by omega)
        (show j ≤ 0 by omega)
      omega
    simp [hn]

private theorem column_one (n : ℕ) (hn : 1 ≤ n) : a391810_T n 1 = 1 := by
  rw [columns_small n 1 (by decide) hn]
  rw [show Finset.Icc (-(↑(1 : ℕ) : ℤ)) (-1) = {-1} by decide]
  norm_num [Finset.sum_range_succ]

private theorem column_two (n : ℕ) (hn : 2 ≤ n) : a391810_T n 2 = -((n : ℚ) - 2) := by
  rw [columns_small n 2 (by decide) hn]
  rw [show Finset.Icc (-(↑(2 : ℕ) : ℤ)) (-1) = {-2, -1} by decide]
  norm_num [Finset.sum_range_succ, sub_eq_add_neg]
  have ht : (((n : ℤ) - 1).toNat : ℚ) = (n : ℚ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (n : ℤ) - 1 by omega)
  rw [sub_eq_add_neg] at ht
  rw [ht]
  ring

private theorem column_three_sum (n : ℕ) (hn : 3 ≤ n) :
    a391810_T n 3 = (((n : ℤ) - 1).toNat.choose 2 : ℚ) + 1 := by
  rw [columns_small n 3 (by decide) hn]
  rw [show Finset.Icc (-(↑(3 : ℕ) : ℤ)) (-1) = {-3, -2, -1} by decide]
  norm_num [Finset.sum_range_succ, sub_eq_add_neg]
  ring

private theorem column_four_sum (n : ℕ) (hn : 4 ≤ n) :
    a391810_T n 4 = -(((n : ℤ) - 1).toNat.choose 3 : ℚ) -
      (((n : ℤ) - 2).toNat : ℚ) + 1 := by
  rw [columns_small n 4 (by decide) hn]
  rw [show Finset.Icc (-(↑(4 : ℕ) : ℤ)) (-1) = {-4, -3, -2, -1} by decide]
  norm_num [Finset.sum_range_succ, sub_eq_add_neg]
  ring

private theorem cast_toNat_sub (n k : ℕ) (h : k ≤ n) :
    (((n : ℤ) - (k : ℤ)).toNat : ℚ) = (n : ℚ) - (k : ℚ) := by
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (n : ℤ) - (k : ℤ) by omega)

private theorem cast_choose_two (m : ℕ) (hm : 1 ≤ m) :
    (m.choose 2 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq m 1)
  push_cast at h
  rw [Nat.choose_one_right, Nat.cast_sub hm] at h
  apply (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).2
  simpa using h

private theorem cast_choose_three (m : ℕ) (hm : 2 ≤ m) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  have h := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq m 2)
  push_cast at h
  rw [cast_choose_two m (by omega), Nat.cast_sub hm] at h
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨column_zero, column_one, column_two, ?_, ?_⟩
  · intro n hn
    rw [column_three_sum n hn, cast_choose_two _ (by omega)]
    rw [show (((n : ℤ) - 1).toNat : ℚ) = (n : ℚ) - 1 from cast_toNat_sub n 1 (by omega)]
    ring
  · intro n hn
    rw [column_four_sum n hn, cast_choose_three _ (by omega)]
    rw [show (((n : ℤ) - 1).toNat : ℚ) = (n : ℚ) - 1 from cast_toNat_sub n 1 (by omega),
      show (((n : ℤ) - 2).toNat : ℚ) = (n : ℚ) - 2 from cast_toNat_sub n 2 (by omega)]
    ring
