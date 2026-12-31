import StarTreeGreenMinimax.Defs

namespace StarTreeGreenMinimax

open Finset

noncomputable section

theorem tree_multiplier_positivity (k d : ℕ) (hk : 3 ≤ k) (hd : d ≤ k) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / ((k : ℝ) - 1)) :
    0 < 1 - (d : ℝ) * (r ^ 2 / (1 + r ^ 2)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hkr : ((k : ℝ) - 1) * r ≤ 1 := by
    exact (le_div_iff₀' hk1_pos).mp hr1
  have hr_half : r ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    have hinv : 1 / ((k : ℝ) - 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hkr2 : ((k : ℝ) - 1) * r ^ 2 ≤ r := by
    calc
      ((k : ℝ) - 1) * r ^ 2 = (((k : ℝ) - 1) * r) * r := by ring
      _ ≤ 1 * r := mul_le_mul_of_nonneg_right hkr hr0.le
      _ = r := one_mul r
  have hkr2_lt : (k : ℝ) * r ^ 2 < 1 + r ^ 2 := by
    have : (k : ℝ) * r ^ 2 = ((k : ℝ) - 1) * r ^ 2 + r ^ 2 := by ring
    linarith
  have hdr : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
  have hdr2_lt : (d : ℝ) * r ^ 2 < 1 + r ^ 2 := by
    have : (d : ℝ) * r ^ 2 ≤ (k : ℝ) * r ^ 2 :=
      mul_le_mul_of_nonneg_right hdr (sq_nonneg r)
    linarith
  rw [sub_pos, mul_div_assoc', div_lt_one h1r2]
  exact hdr2_lt

private lemma sum_fin_range_sub_pow {r : ℝ} (a m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 - r ^ 2) * r ^ (2 * (a + j))) =
      r ^ (2 * a) - r ^ (2 * (a + m)) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 2 * (a + m) = 2 * a + 2 * m := by ring
      have h2 : 2 * (a + (m + 1)) = 2 * a + 2 * m + 2 := by ring
      rw [h1, h2, pow_add r (2 * a + 2 * m) 2]
      ring

private lemma sum_fin_range_sub_rev {r : ℝ} (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 - r ^ 2) * r ^ (2 * (m - j))) =
      r ^ 2 - r ^ (2 * (m + 1)) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ']
      have hshift :
          ∑ j ∈ Finset.range m, (1 - r ^ 2) * r ^ (2 * (m + 1 - (j + 1))) =
            ∑ j ∈ Finset.range m, (1 - r ^ 2) * r ^ (2 * (m - j)) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        congr 2
        omega
      rw [hshift, ih]
      have h0 : m + 1 - 0 = m + 1 := by omega
      rw [h0]
      have h2 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
      rw [h2, pow_add r (2 * (m + 1)) 2]
      ring

private lemma arm_away_mul_sum {r : ℝ} (m d0 : ℕ) (hm : 1 ≤ m) :
    ∑ j : Fin m,
      ((1 + r ^ 2 - (if j.val + 1 < m then 2 else 1) * r ^ 2) *
        r ^ (2 * (d0 + j.val + 1))) = r ^ (2 * (d0 + 1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (1 + r ^ 2 - (if j + 1 < m then 2 else 1) * r ^ 2) *
      r ^ (2 * (d0 + j + 1)))]
  have hm_eq : (m - 1) + 1 = m := by omega
  have hsplit_sum := Finset.sum_range_succ (fun j =>
    (1 + r ^ 2 - (if j + 1 < m then 2 else 1) * r ^ 2) *
      r ^ (2 * (d0 + j + 1))) (m - 1)
  rw [hm_eq] at hsplit_sum
  rw [hsplit_sum]
  have hprefix :
      ∑ j ∈ Finset.range (m - 1),
        (1 + r ^ 2 - (if j + 1 < m then 2 else 1) * r ^ 2) *
          r ^ (2 * (d0 + j + 1)) =
      ∑ j ∈ Finset.range (m - 1), (1 - r ^ 2) * r ^ (2 * ((d0 + 1) + j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjlt : j < m - 1 := Finset.mem_range.mp hj
    have hif : j + 1 < m := by omega
    simp only [hif, ↓reduceIte]
    have hexp : d0 + j + 1 = d0 + 1 + j := by omega
    rw [hexp]
    ring
  rw [hprefix, sum_fin_range_sub_pow (r := r) (d0 + 1) (m - 1)]
  have hlast_not : ¬(m < m) := Nat.lt_irrefl m
  simp only [hlast_not, ↓reduceIte]
  have hexp_last : d0 + (m - 1) + 1 = d0 + 1 + (m - 1) := by omega
  rw [hexp_last]
  ring

private lemma arm_self_mul_sum {r : ℝ} (m : ℕ) (j0 : Fin m) :
    ∑ j : Fin m,
      ((1 + r ^ 2 - (if j.val + 1 < m then 2 else 1) * r ^ 2) *
        r ^ (2 * Int.natAbs ((j.val : ℤ) - (j0.val : ℤ)))) =
      1 + r ^ 2 - r ^ (2 * (j0.val + 1)) := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos j0).ne')
  let f : ℕ → ℝ := fun j =>
    (1 + r ^ 2 - (if j + 1 < m then 2 else 1) * r ^ 2) *
      r ^ (2 * Int.natAbs ((j : ℤ) - (j0.val : ℤ)))
  change ∑ j : Fin m, f j.val = _
  rw [Fin.sum_univ_eq_sum_range]
  have hj0_lt : j0.val < m := j0.isLt
  have hsplit : m = (j0.val + 1) + (m - (j0.val + 1)) := by omega
  have hsum_split :
      ∑ j ∈ Finset.range m, f j =
        (∑ j ∈ Finset.range j0.val, f j) + f j0.val +
          (∑ j ∈ Finset.range (m - (j0.val + 1)), f (j0.val + 1 + j)) := by
    conv_lhs => rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsum_split]
  have hleft :
      ∑ j ∈ Finset.range j0.val, f j = r ^ 2 - r ^ (2 * (j0.val + 1)) := by
    have hcongr :
        ∑ j ∈ Finset.range j0.val, f j =
          ∑ j ∈ Finset.range j0.val, (1 - r ^ 2) * r ^ (2 * (j0.val - j)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjlt : j < j0.val := Finset.mem_range.mp hj
      have hjm : j + 1 < m := by omega
      have hnat : Int.natAbs ((j : ℤ) - (j0.val : ℤ)) = j0.val - j := by
        have : (j : ℤ) - (j0.val : ℤ) = -((j0.val - j : ℕ) : ℤ) := by omega
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      dsimp only [f]
      simp only [hjm, ↓reduceIte, hnat]
      ring
    rw [hcongr, sum_fin_range_sub_rev (r := r) j0.val]
  by_cases htop : j0.val + 1 < m
  · have hright_pos : 1 ≤ m - (j0.val + 1) := by omega
    have hright :
        ∑ j ∈ Finset.range (m - (j0.val + 1)), f (j0.val + 1 + j) = r ^ 2 := by
      have hcongr :
          ∑ j ∈ Finset.range (m - (j0.val + 1)), f (j0.val + 1 + j) =
            ∑ j : Fin (m - (j0.val + 1)),
              (1 + r ^ 2 - (if (j : ℕ) + 1 < m - (j0.val + 1) then 2 else 1) * r ^ 2) *
                r ^ (2 * (0 + (j : ℕ) + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          (1 + r ^ 2 - (if j + 1 < m - (j0.val + 1) then 2 else 1) * r ^ 2) *
            r ^ (2 * (0 + j + 1)))]
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp only [f]
        have hif : (j0.val + 1 + j + 1 < m) ↔ (j + 1 < m - (j0.val + 1)) := by omega
        have hnat : Int.natAbs (((j0.val + 1 + j : ℕ) : ℤ) - (j0.val : ℤ)) = 0 + j + 1 := by
          have : ((j0.val + 1 + j : ℕ) : ℤ) - (j0.val : ℤ) = ((0 + j + 1 : ℕ) : ℤ) := by omega
          rw [this, Int.natAbs_natCast]
        simp only [hif, hnat]
      rw [hcongr]
      exact arm_away_mul_sum (r := r) (m - (j0.val + 1)) 0 hright_pos
    have hmid : f j0.val = 1 - r ^ 2 := by
      dsimp only [f]
      simp only [htop, ↓reduceIte, sub_self, Int.natAbs_zero, mul_zero, pow_zero, mul_one]
      ring
    rw [hleft, hmid, hright]
    ring
  · have hm_eq : m - (j0.val + 1) = 0 := by omega
    rw [hm_eq, Finset.sum_range_zero, add_zero]
    have hmid : f j0.val = 1 := by
      dsimp only [f]
      simp only [htop, ↓reduceIte, sub_self, Int.natAbs_zero, mul_zero, pow_zero, mul_one]
      ring
    rw [hleft, hmid]
    ring

theorem star_telescoping_identity (k : ℕ) (L : Fin k → ℕ) (hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (_hr0 : 0 < r) (v : StarVertex L) :
    ∑ u : StarVertex L, starMultiplier L r u * r ^ (2 * starDist L u v) = 1 := by
  have h1r2 : 1 + r ^ 2 ≠ 0 := by positivity
  suffices hmul :
      ∑ u : StarVertex L,
        ((1 + r ^ 2) * starMultiplier L r u) * r ^ (2 * starDist L u v) = 1 + r ^ 2 by
    have hpull :
        ∑ u : StarVertex L,
          ((1 + r ^ 2) * starMultiplier L r u) * r ^ (2 * starDist L u v) =
          (1 + r ^ 2) * ∑ u : StarVertex L, starMultiplier L r u * r ^ (2 * starDist L u v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro u _
      ring
    rw [hpull] at hmul
    exact mul_left_cancel₀ h1r2 (by linarith)
  have hmult_eq :
      ∀ u : StarVertex L,
        (1 + r ^ 2) * starMultiplier L r u = 1 + r ^ 2 - (starDegInt L u : ℝ) * r ^ 2 := by
    intro u
    unfold starMultiplier
    field_simp
  simp_rw [hmult_eq]
  rw [Fintype.sum_option]
  rw [Fintype.sum_sigma]
  cases v with
  | none =>
      have hhub :
          (1 + r ^ 2 - (starDegInt L none : ℝ) * r ^ 2) * r ^ (2 * starDist L none none) =
            1 + r ^ 2 - (k : ℝ) * r ^ 2 := by
        unfold starDegInt starDist
        simp
      have harms :
          ∑ i : Fin k, ∑ j : Fin (L i - 1),
            (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
              r ^ (2 * starDist L (some ⟨i, j⟩) none) = (k : ℝ) * r ^ 2 := by
        have heach :
            ∀ i : Fin k,
              ∑ j : Fin (L i - 1),
                (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                  r ^ (2 * starDist L (some ⟨i, j⟩) none) = r ^ 2 := by
          intro i
          have hm : 1 ≤ L i - 1 := by have := hL i; omega
          have hcongr :
              ∑ j : Fin (L i - 1),
                (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                  r ^ (2 * starDist L (some ⟨i, j⟩) none) =
                ∑ j : Fin (L i - 1),
                  (1 + r ^ 2 - (if j.val + 1 < L i - 1 then 2 else 1) * r ^ 2) *
                    r ^ (2 * (0 + j.val + 1)) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            unfold starDegInt starDist
            by_cases hif : j.val + 1 < L i - 1
            · simp [hif]
            · simp [hif]
          rw [hcongr, arm_away_mul_sum (r := r) (L i - 1) 0 hm]
        simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hhub, harms]
      ring
  | some v0 =>
      rcases v0 with ⟨i0, j0⟩
      have hhub :
          (1 + r ^ 2 - (starDegInt L none : ℝ) * r ^ 2) *
            r ^ (2 * starDist L none (some ⟨i0, j0⟩)) =
            (1 + r ^ 2 - (k : ℝ) * r ^ 2) * r ^ (2 * (j0.val + 1)) := by
        unfold starDegInt starDist
        simp
      have heach_ne :
          ∀ i : Fin k, i ≠ i0 →
            ∑ j : Fin (L i - 1),
              (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                r ^ (2 * starDist L (some ⟨i, j⟩) (some ⟨i0, j0⟩)) =
              r ^ (2 * (j0.val + 2)) := by
        intro i hi
        have hm : 1 ≤ L i - 1 := by have := hL i; omega
        have hcongr :
            ∑ j : Fin (L i - 1),
              (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                r ^ (2 * starDist L (some ⟨i, j⟩) (some ⟨i0, j0⟩)) =
              ∑ j : Fin (L i - 1),
                (1 + r ^ 2 - (if j.val + 1 < L i - 1 then 2 else 1) * r ^ 2) *
                  r ^ (2 * ((j0.val + 1) + j.val + 1)) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold starDegInt starDist
          have hexp : j.val + j0.val + 2 = (j0.val + 1) + j.val + 1 := by omega
          by_cases hif : j.val + 1 < L i - 1
          · simp [hi, hif, hexp]
          · simp [hi, hif, hexp]
        rw [hcongr, arm_away_mul_sum (r := r) (L i - 1) (j0.val + 1) hm]
      have hself :
          ∑ j : Fin (L i0 - 1),
            (1 + r ^ 2 - (starDegInt L (some ⟨i0, j⟩) : ℝ) * r ^ 2) *
              r ^ (2 * starDist L (some ⟨i0, j⟩) (some ⟨i0, j0⟩)) =
            1 + r ^ 2 - r ^ (2 * (j0.val + 1)) := by
        have hcongr :
            ∑ j : Fin (L i0 - 1),
              (1 + r ^ 2 - (starDegInt L (some ⟨i0, j⟩) : ℝ) * r ^ 2) *
                r ^ (2 * starDist L (some ⟨i0, j⟩) (some ⟨i0, j0⟩)) =
              ∑ j : Fin (L i0 - 1),
                (1 + r ^ 2 - (if j.val + 1 < L i0 - 1 then 2 else 1) * r ^ 2) *
                  r ^ (2 * Int.natAbs ((j.val : ℤ) - (j0.val : ℤ))) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          unfold starDegInt starDist
          by_cases hif : j.val + 1 < L i0 - 1
          · simp [hif]
          · simp [hif]
        rw [hcongr, arm_self_mul_sum (r := r) (L i0 - 1) j0]
      have harms :
          ∑ i : Fin k, ∑ j : Fin (L i - 1),
            (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
              r ^ (2 * starDist L (some ⟨i, j⟩) (some ⟨i0, j0⟩)) =
            (1 + r ^ 2 - r ^ (2 * (j0.val + 1))) + ((k : ℝ) - 1) * r ^ (2 * (j0.val + 2)) := by
        have hk_pos : 0 < k := Fin.pos i0
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        rw [hself]
        have hrest :
            ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin (L i - 1),
              (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                r ^ (2 * starDist L (some ⟨i, j⟩) (some ⟨i0, j0⟩)) =
              ((k : ℝ) - 1) * r ^ (2 * (j0.val + 2)) := by
          have hcongr :
              ∑ i ∈ Finset.univ.erase i0, ∑ j : Fin (L i - 1),
                (1 + r ^ 2 - (starDegInt L (some ⟨i, j⟩) : ℝ) * r ^ 2) *
                  r ^ (2 * starDist L (some ⟨i, j⟩) (some ⟨i0, j0⟩)) =
                ∑ _i ∈ Finset.univ.erase i0, r ^ (2 * (j0.val + 2)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact heach_ne i (Finset.mem_erase.mp hi).1
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hk_pos, Nat.cast_one]
        rw [hrest]
      rw [hhub, harms]
      have hpow2 : r ^ (2 * (j0.val + 2)) = r ^ (2 * (j0.val + 1)) * r ^ 2 := by
        have : 2 * (j0.val + 2) = 2 * (j0.val + 1) + 2 := by omega
        rw [this, pow_add]
      rw [hpow2]
      ring

end

end StarTreeGreenMinimax
