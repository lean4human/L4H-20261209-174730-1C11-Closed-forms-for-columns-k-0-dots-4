import Mathlib

/-- Laurent monomial `x^k` with coefficient one in `ℚ((x))` (note.tex, eq. (series)). -/
noncomputable def a391810_x (k : ℤ) : LaurentSeries ℚ := HahnSeries.single k 1

/-- The `j`th summand `x^j (1 - x^j)^(n+j)` of `S_n(x)`; integer powers are taken
in the Laurent field `ℚ((x))` (note.tex, eq. (series)). -/
noncomputable def a391810_summand (n : ℕ) (j : ℤ) : LaurentSeries ℚ :=
  a391810_x j * (1 - a391810_x j) ^ ((n : ℤ) + j)

/-- `T(n,k) = [x^{-k}] S_n(x)`, the coefficientwise sum over all `j ∈ ℤ` of the
`x^{-k}` coefficients of the summands (note.tex, eq. (series)). -/
noncomputable def a391810_T (n k : ℕ) : ℚ :=
  ∑ᶠ j : ℤ, (a391810_summand n j).coeff (-(k : ℤ))

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 1 ≤ n → a391810_T n 0 = -1) ∧
  (∀ n : ℕ, 1 ≤ n → a391810_T n 1 = 1) ∧
  (∀ n : ℕ, 2 ≤ n → a391810_T n 2 = -((n : ℚ) - 2)) ∧
  (∀ n : ℕ, 3 ≤ n → a391810_T n 3 = (n : ℚ) * ((n : ℚ) - 3) / 2 + 2) ∧
  (∀ n : ℕ, 4 ≤ n →
    a391810_T n 4 = -(((n : ℚ) - 3) * ((n : ℚ) ^ 2 - 3 * (n : ℚ) + 8)) / 6)
