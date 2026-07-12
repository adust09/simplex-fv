import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-!
# Leader-randomness bounds (Phase 2 of Theorems 3.3 / 3.4)

The two probability facts that Theorems 3.3 and 3.4 consume, proved rather than
axiomatized (they were Phase 1 axioms in `Simplex/Axioms.lean`):

* `Simplex.consecutiveCorruptProb_bound` — in `m` iterations with each leader
  `L_i := H*(i) mod n` corrupt independently with probability `f/n ≤ 1/3`, the
  probability that some window of `k` consecutive leaders is entirely corrupt is
  at most `(m − k + 1)/2^k` (a union bound over the `m − k + 1` windows, each of
  probability `(1/3)^k ≤ (1/2)^k`) — negligible once `k = ω(log λ)`.
* `Simplex.expectedLeaderOffset_le` — with each leader honest independently with
  probability `(n − f)/n ≥ 2/3`, the offset `X` to the next honest leader is
  geometric, and at the worst case `P[X = j] = (1/3)^j · (2/3)` its expectation
  is exactly `1/2`.

Both are elementary independent-coin arguments, per the formalization strategy:
the finite coin space `Fin m → Bool` carries the explicit product weight
`∏ i, (if ω i then q else 1 − q)` (`Simplex.LeaderCoins`), and the geometric
expectation is the standard series `∑' j, j·x^j = x/(1−x)²`. No concentration
machinery is used.
-/

namespace Simplex

namespace LeaderCoins

variable {m : ℕ}

/-- The probability weight of one outcome of `m` independent corruption
    indicators, each corrupt (`true`) with probability `q`. -/
def weight (q : ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i, (if ω i then q else 1 - q)

theorem weight_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (ω : Fin m → Bool) :
    0 ≤ weight q ω :=
  Finset.prod_nonneg fun i _ => by split <;> linarith

open Classical in
/-- The probability of an event over the `m`-coin space: the total weight of the
    outcomes in `E`. -/
noncomputable def prob (q : ℝ) (m : ℕ) (E : Set (Fin m → Bool)) : ℝ :=
  ∑ ω : Fin m → Bool, if ω ∈ E then weight q ω else 0

theorem prob_mono {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {E F : Set (Fin m → Bool)}
    (hEF : E ⊆ F) : prob q m E ≤ prob q m F := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : ω ∈ E
  · rw [if_pos h, if_pos (hEF h)]
  · rw [if_neg h]
    split
    · exact weight_nonneg h0 h1 ω
    · exact le_rfl

/-- Union bound over finitely many events. -/
theorem prob_biUnion_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (r : ℕ)
    (A : ℕ → Set (Fin m → Bool)) :
    prob q m (⋃ s ∈ Finset.range r, A s) ≤ ∑ s ∈ Finset.range r, prob q m (A s) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hterm : ∀ s, s ∈ Finset.range r →
      (0:ℝ) ≤ if ω ∈ A s then weight q ω else 0 := fun s _ => by
    split
    · exact weight_nonneg h0 h1 ω
    · exact le_rfl
  by_cases h : ω ∈ ⋃ s ∈ Finset.range r, A s
  · rw [if_pos h]
    obtain ⟨s, hs, hωs⟩ := Set.mem_iUnion₂.mp h
    calc weight q ω = if ω ∈ A s then weight q ω else 0 := (if_pos hωs).symm
      _ ≤ ∑ s' ∈ Finset.range r, if ω ∈ A s' then weight q ω else 0 :=
          Finset.single_le_sum hterm hs
  · rw [if_neg h]
    exact Finset.sum_nonneg hterm

/-- The probability that all coordinates in `S` come up corrupt is `q^|S|`: the
    indicator-weighted sum factorizes coordinatewise (`Fintype.prod_sum`), each
    constrained coordinate contributing `q` and each free one `q + (1−q) = 1`. -/
theorem prob_cylinder (q : ℝ) (S : Finset (Fin m)) :
    prob q m {ω | ∀ i ∈ S, ω i = true} = q ^ S.card := by
  classical
  set g : Fin m → Bool → ℝ := fun i b =>
    if i ∈ S then (if b then q else 0) else (if b then q else 1 - q) with hg
  calc prob q m {ω | ∀ i ∈ S, ω i = true}
      = ∑ ω : Fin m → Bool, ∏ i, g i (ω i) := by
        unfold prob
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : ∀ i ∈ S, ω i = true
        · rw [if_pos (show ω ∈ {ω : Fin m → Bool | ∀ i ∈ S, ω i = true} from h)]
          unfold weight
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [hg]
          by_cases hiS : i ∈ S
          · rw [if_pos hiS, h i hiS]
            simp
          · rw [if_neg hiS]
        · rw [if_neg (show ω ∉ {ω : Fin m → Bool | ∀ i ∈ S, ω i = true} from h)]
          push Not at h
          obtain ⟨i₀, hi₀S, hi₀⟩ := h
          refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
          simp only [hg]
          rw [if_pos hi₀S]
          simp [hi₀]
    _ = ∏ i, ∑ b : Bool, g i b := (Fintype.prod_sum g).symm
    _ = ∏ i, (if i ∈ S then q else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hiS : i ∈ S <;> simp [hg, hiS]
    _ = q ^ S.card := by
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The event that leaders `s, s+1, …, s+k−1` are all corrupt. -/
def runFrom (m s k : ℕ) : Set (Fin m → Bool) :=
  {ω | ∀ i : Fin m, s ≤ (i : ℕ) ∧ (i : ℕ) < s + k → ω i = true}

/-- The event that *some* window of `k` consecutive leaders among the `m`
    iterations is entirely corrupt. -/
def hasRun (m k : ℕ) : Set (Fin m → Bool) :=
  {ω | ∃ s, s + k ≤ m ∧ ω ∈ runFrom m s k}

/-- The window `{i | s ≤ i < s + k}` inside `Fin m` has exactly `k` elements
    (it is the image of `Fin k` under `j ↦ s + j`). -/
theorem card_window (m s k : ℕ) (h : s + k ≤ m) :
    (Finset.univ.filter fun i : Fin m => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k).card = k := by
  have himg : (Finset.univ.filter fun i : Fin m => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k)
      = Finset.image (fun j : Fin k => (⟨s + (j : ℕ), by omega⟩ : Fin m))
          Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨(i : ℕ) - s, by omega⟩,
        Fin.ext (by show s + ((i : ℕ) - s) = (i : ℕ); omega)⟩
    · rintro ⟨j, rfl⟩
      have hj := j.isLt
      exact ⟨by show s ≤ s + (j : ℕ); omega, by show s + (j : ℕ) < s + k; omega⟩
  have hinj : Function.Injective
      (fun j : Fin k => (⟨s + (j : ℕ), by omega⟩ : Fin m)) := by
    intro j₁ j₂ hj
    have hval : s + (j₁ : ℕ) = s + (j₂ : ℕ) := congrArg Fin.val hj
    exact Fin.ext (by omega)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

/-- A full window of `k` consecutive corrupt leaders has probability `q^k`. -/
theorem prob_runFrom (q : ℝ) (s k : ℕ) (h : s + k ≤ m) :
    prob q m (runFrom m s k) = q ^ k := by
  classical
  have hset : runFrom m s k
      = {ω | ∀ i ∈ Finset.univ.filter
              fun i : Fin m => s ≤ (i : ℕ) ∧ (i : ℕ) < s + k, ω i = true} := by
    ext ω
    simp [runFrom]
  rw [hset, prob_cylinder, card_window m s k h]

theorem hasRun_subset_biUnion (m k : ℕ) :
    hasRun m k ⊆ ⋃ s ∈ Finset.range (m - k + 1), runFrom m s k := by
  rintro ω ⟨s, hs, hω⟩
  exact Set.mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr (by omega), hω⟩

end LeaderCoins

/-- **The leader-rotation probability (Theorem 3.3), defined.** The probability —
    over `m` independent leader coins, each corrupt with the worst-case rate
    `f/n ≤ 1/3` — that some window of `k` consecutive leaders is entirely corrupt.
    Replaces the Phase 1 axiom of the same name. -/
noncomputable def consecutiveCorruptProb (m k : ℕ) : ℝ :=
  LeaderCoins.prob (1/3) m (LeaderCoins.hasRun m k)

/-- **Leader-rotation tail bound (Theorem 3.3), proved.** A union bound over the
    `m − k + 1` windows, each of probability `(1/3)^k ≤ (1/2)^k`, gives
    `consecutiveCorruptProb m k ≤ (m − k + 1)/2^k` — negligible once
    `k = ω(log λ)`. Replaces the Phase 1 axiom of the same name (which had no
    `k ≤ m` hypothesis: an actual probability is nonnegative, so the stated real
    bound needs `k ≤ m` to keep the right side nonnegative).
    Source: Chan & Pass, Simplex Consensus, Theorem 3.3. -/
theorem consecutiveCorruptProb_bound (m k : ℕ) (hk : k ≤ m) :
    consecutiveCorruptProb m k ≤ ((m : ℝ) - (k : ℝ) + 1) / 2 ^ k := by
  have h0 : (0:ℝ) ≤ 1/3 := by norm_num
  have h1 : (1:ℝ)/3 ≤ 1 := by norm_num
  calc consecutiveCorruptProb m k
      ≤ LeaderCoins.prob (1/3) m
          (⋃ s ∈ Finset.range (m - k + 1), LeaderCoins.runFrom m s k) :=
        LeaderCoins.prob_mono h0 h1 (LeaderCoins.hasRun_subset_biUnion m k)
    _ ≤ ∑ s ∈ Finset.range (m - k + 1),
          LeaderCoins.prob (1/3) m (LeaderCoins.runFrom m s k) :=
        LeaderCoins.prob_biUnion_le h0 h1 _ _
    _ = ∑ _s ∈ Finset.range (m - k + 1), (1/3 : ℝ) ^ k :=
        Finset.sum_congr rfl fun s hs =>
          LeaderCoins.prob_runFrom (1/3) s k
            (by have := Finset.mem_range.mp hs; omega)
    _ = ((m - k + 1 : ℕ) : ℝ) * (1/3 : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((m - k + 1 : ℕ) : ℝ) * (1/2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ h0 (by norm_num) k) (Nat.cast_nonneg _)
    _ = ((m : ℝ) - (k : ℝ) + 1) / 2 ^ k := by
        rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one, one_div_pow, mul_one_div]

/-- **The worst-case leader-offset distribution (Theorem 3.4).** Each leader is
    honest independently with probability `(n − f)/n ≥ 2/3`, so the offset `X` to
    the next honest leader is geometric; at the worst case `P[X = j] = (1/3)^j · (2/3)`. -/
noncomputable def leaderOffsetDist (j : ℕ) : ℝ := (1/3) ^ j * (2/3)

/-- `leaderOffsetDist` is a genuine probability distribution: it sums to `1`. -/
theorem leaderOffsetDist_tsum : ∑' j : ℕ, leaderOffsetDist j = 1 := by
  unfold leaderOffsetDist
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- **The expected leader offset (Theorem 3.4), defined.** `E[X]` for the
    worst-case geometric offset distribution. Replaces the Phase 1 axiom of the
    same name. -/
noncomputable def expectedLeaderOffset : ℝ :=
  ∑' j : ℕ, (j : ℝ) * leaderOffsetDist j

/-- `E[X] = ∑ j·(1/3)^j·(2/3) = (2/3) · (1/3)/(1 − 1/3)² = 1/2`, by the standard
    geometric series `∑' j, j·x^j = x/(1−x)²`. -/
theorem expectedLeaderOffset_eq : expectedLeaderOffset = 1 / 2 := by
  unfold expectedLeaderOffset leaderOffsetDist
  have h : ∀ j : ℕ, (j : ℝ) * ((1/3) ^ j * (2/3)) = ((j : ℝ) * (1/3) ^ j) * (2/3) :=
    fun j => by ring
  rw [tsum_congr h, tsum_mul_right, tsum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; norm_num)]
  norm_num

/-- **Expected leader-offset bounds (Theorem 3.4), proved.** `0 ≤ E[X] ≤ 1/2`.
    Replace the Phase 1 axioms of the same names.
    Source: Chan & Pass, Simplex Consensus, Theorem 3.4. -/
theorem expectedLeaderOffset_nonneg : 0 ≤ expectedLeaderOffset := by
  rw [expectedLeaderOffset_eq]
  norm_num

theorem expectedLeaderOffset_le : expectedLeaderOffset ≤ 1 / 2 :=
  le_of_eq expectedLeaderOffset_eq

end Simplex
