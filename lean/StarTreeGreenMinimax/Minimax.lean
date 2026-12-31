import StarTreeGreenMinimax.Defs

namespace StarTreeGreenMinimax

open Finset

noncomputable section

private lemma natAbs_sub_eq_left {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by
  have h0 : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
  have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (a : ℤ) - (b : ℤ) :=
    Int.natAbs_of_nonneg h0
  omega

private lemma natAbs_sub_eq_right {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by
  have h0 : (0 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
  have h1 : (Int.natAbs ((a : ℤ) - (b : ℤ)) : ℤ) = (b : ℤ) - (a : ℤ) := by
    rw [← Int.natAbs_neg, neg_sub]
    exact Int.natAbs_of_nonneg h0
  omega

private lemma neighbor_sum_none {k : ℕ} (L : Fin k → ℕ) (hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (v : StarVertex L) :
    (∑ n : StarVertex L, if starAdjB L none n then starGStar L r n v else 0) =
      ∑ i : Fin k, starGStar L r (some ⟨i, ⟨0, by have := hL i; omega⟩⟩) v := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hnone : (if starAdjB L none none then starGStar L r none v else 0) = 0 := by
    simp [starAdjB]
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hm : 0 < L i - 1 := by have := hL i; omega
  let z0 : Fin (L i - 1) := ⟨0, hm⟩
  rw [Finset.sum_eq_single z0]
  · simp [starAdjB, z0]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [starAdjB, hj0]
  · intro hz
    exact absurd (Finset.mem_univ z0) hz

private lemma neighbor_sum_some {k : ℕ} (L : Fin k → ℕ) (_hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (i1 : Fin k) (j1 : Fin (L i1 - 1)) (v : StarVertex L) :
    (∑ n : StarVertex L, if starAdjB L (some ⟨i1, j1⟩) n then starGStar L r n v else 0) =
      (if j1.val = 0 then starGStar L r none v else 0) +
      (if h0 : 0 < j1.val then
        starGStar L r (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) v else 0) +
      (if h1 : j1.val + 1 < L i1 - 1 then
        starGStar L r (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) v else 0) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hhub :
      (if starAdjB L (some ⟨i1, j1⟩) none then starGStar L r none v else 0) =
        if j1.val = 0 then starGStar L r none v else 0 := by
    by_cases h0 : j1.val = 0 <;> simp [starAdjB, h0]
  rw [hhub]
  have hother :
      ∑ i : Fin k, ∑ j : Fin (L i - 1),
        (if starAdjB L (some ⟨i1, j1⟩) (some ⟨i, j⟩) then
          starGStar L r (some ⟨i, j⟩) v else 0) =
      ∑ j : Fin (L i1 - 1),
        (if starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, j⟩) then
          starGStar L r (some ⟨i1, j⟩) v else 0) := by
    rw [Finset.sum_eq_single i1]
    · intro i _ hi
      refine Finset.sum_eq_zero ?_
      intro j _
      have hne : i1 ≠ i := hi.symm
      simp [starAdjB, hne]
    · intro hi1
      exact absurd (Finset.mem_univ i1) hi1
  rw [hother]
  let m := L i1 - 1
  let f : Fin m → ℝ := fun j =>
    if starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, j⟩) then
      starGStar L r (some ⟨i1, j⟩) v else 0
  change _ + ∑ j : Fin m, f j = _
  have hf_eq : ∀ j : Fin m,
      f j =
        (if h0 : 0 < j1.val then
          if j = ⟨j1.val - 1, by omega⟩ then starGStar L r (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) v else 0
        else 0) +
        (if h1 : j1.val + 1 < m then
          if j = ⟨j1.val + 1, h1⟩ then starGStar L r (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) v else 0
        else 0) := by
    intro j
    dsimp only [f, m] at *
    by_cases h0 : 0 < j1.val <;> by_cases h1 : j1.val + 1 < L i1 - 1
    · by_cases hj_lo : j = ⟨j1.val - 1, by omega⟩
      · subst hj_lo
        have hne : (⟨j1.val - 1, by omega⟩ : Fin (L i1 - 1)) ≠ ⟨j1.val + 1, h1⟩ := by
          intro h; simp [Fin.ext_iff] at h
        have hadj : starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) = true := by
          simp [starAdjB]; omega
        simp [h0, h1, hne, hadj]
      · by_cases hj_hi : j = ⟨j1.val + 1, h1⟩
        · subst hj_hi
          have hadj : starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) = true := by
            simp [starAdjB]
          simp [h0, h1, hj_lo, hadj]
        · have hnot : ¬(j1.val + 1 = j.val ∨ j.val + 1 = j1.val) := by
            intro h; rcases h with h | h
            · exact hj_hi (Fin.ext h.symm)
            · exact hj_lo (Fin.ext (show j.val = j1.val - 1 by omega))
          simp [h0, h1, hj_lo, hj_hi, starAdjB, hnot]
    · by_cases hj_lo : j = ⟨j1.val - 1, by omega⟩
      · subst hj_lo
        have hadj : starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) = true := by
          simp [starAdjB]; omega
        simp [h0, h1, hadj]
      · have hnot : ¬(j1.val + 1 = j.val ∨ j.val + 1 = j1.val) := by
          have hjlt := j.isLt
          intro h; rcases h with h | h
          · exact h1 (by omega)
          · exact hj_lo (Fin.ext (show j.val = j1.val - 1 by omega))
        simp [h0, h1, hj_lo, starAdjB, hnot]
    · by_cases hj_hi : j = ⟨j1.val + 1, h1⟩
      · subst hj_hi
        have hadj : starAdjB L (some ⟨i1, j1⟩) (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) = true := by
          simp [starAdjB]
        simp [h0, h1, hadj]
      · have hnot : ¬(j1.val + 1 = j.val ∨ j.val + 1 = j1.val) := by
          intro h; rcases h with h | h
          · exact hj_hi (Fin.ext h.symm)
          · omega
        simp [h0, h1, hj_hi, starAdjB, hnot]
    · have hnot : ¬(j1.val + 1 = j.val ∨ j.val + 1 = j1.val) := by
        intro h; rcases h with h | h
        · have := j.isLt; omega
        · omega
      simp [h0, h1, starAdjB, hnot]
  simp_rw [hf_eq, Finset.sum_add_distrib]
  have s_lo :
      (∑ j : Fin m,
        if h0 : 0 < j1.val then
          if j = ⟨j1.val - 1, by omega⟩ then
            starGStar L r (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) v
          else 0
        else 0) =
      if h0 : 0 < j1.val then
        starGStar L r (some ⟨i1, ⟨j1.val - 1, by omega⟩⟩) v else 0 := by
    by_cases h0 : 0 < j1.val <;> simp [h0]
  have s_hi :
      (∑ j : Fin m,
        if h1 : j1.val + 1 < m then
          if j = ⟨j1.val + 1, h1⟩ then
            starGStar L r (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) v
          else 0
        else 0) =
      if h1 : j1.val + 1 < m then
        starGStar L r (some ⟨i1, ⟨j1.val + 1, h1⟩⟩) v else 0 := by
    by_cases h1 : j1.val + 1 < m <;> simp [h1]
  rw [s_lo, s_hi]
  ring

theorem exponential_kernel_inverse (k : ℕ) (L : Fin k → ℕ) (hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (u v : StarVertex L) :
    starRowMul L r u v = if u = v then 1 else 0 := by
  have hr_ne : r ≠ 0 := hr0.ne'
  have h1r2 : 1 - r ^ 2 ≠ 0 := by
    have : r ^ 2 < 1 := by nlinarith
    linarith
  unfold starRowMul
  cases u with
  | none =>
      rw [neighbor_sum_none L hL r v]
      cases v with
      | none =>
          simp only [↓reduceIte, starWStar, starGStar, starDist]
          have hsum :
              (∑ _i : Fin k, (r / (1 - r ^ 2)) * r ^ (0 + 1)) =
                (k : ℝ) * ((r / (1 - r ^ 2)) * r) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [hsum]
          field_simp
          ring
      | some v0 =>
          rcases v0 with ⟨i0, j0⟩
          have hne : (none : StarVertex L) ≠ some ⟨i0, j0⟩ := by simp
          simp only [hne, ↓reduceIte, starWStar, starGStar, starDist]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          have hrest :
              ∑ i ∈ Finset.univ.erase i0,
                (r / (1 - r ^ 2)) * r ^ (if i = i0 then Int.natAbs ((0 : ℤ) - (j0.val : ℤ)) else 0 + j0.val + 2) =
              ((k : ℝ) - 1) * ((r / (1 - r ^ 2)) * r ^ (j0.val + 2)) := by
            have hk_pos : 0 < k := Fin.pos i0
            have hcongr :
                ∑ i ∈ Finset.univ.erase i0,
                  (r / (1 - r ^ 2)) * r ^ (if i = i0 then Int.natAbs ((0 : ℤ) - (j0.val : ℤ)) else 0 + j0.val + 2) =
                ∑ _i ∈ Finset.univ.erase i0, (r / (1 - r ^ 2)) * r ^ (j0.val + 2) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hii0 : i ≠ i0 := (Finset.mem_erase.mp hi).1
              simp [hii0]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
              Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hk_pos, Nat.cast_one]
          change (↑k + (1 / r + (↑k - 1) * r - ↑k)) * (r / (1 - r ^ 2) * r ^ (j0.val + 1)) -
              ((r / (1 - r ^ 2) * r ^ (if i0 = i0 then Int.natAbs ((0 : ℤ) - (j0.val : ℤ)) else 0 + j0.val + 2)) +
                ∑ i ∈ Finset.univ.erase i0,
                  (r / (1 - r ^ 2)) * r ^ (if i = i0 then Int.natAbs ((0 : ℤ) - (j0.val : ℤ)) else 0 + j0.val + 2)) = 0
          rw [hrest]
          simp only [↓reduceIte, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
          have hp1 : r ^ (j0.val + 1) = r ^ j0.val * r := by rw [pow_succ]
          have hp2 : r ^ (j0.val + 2) = r ^ j0.val * r ^ 2 := by rw [pow_add]
          rw [hp1, hp2]
          field_simp
          ring
  | some u0 =>
      rcases u0 with ⟨i1, j1⟩
      rw [neighbor_sum_some L hL r i1 j1 v]
      have hm : 1 ≤ L i1 - 1 := by have := hL i1; omega
      cases v with
      | none =>
          have hne : (some ⟨i1, j1⟩ : StarVertex L) ≠ none := by simp
          simp only [hne, ↓reduceIte, starWStar, starGStar, starDist]
          by_cases h0 : j1.val = 0 <;> by_cases h1 : j1.val + 1 < L i1 - 1
          · split_ifs <;> try omega
            simp only [h0, Nat.zero_add]
            field_simp; ring
          · split_ifs <;> try omega
            simp only [h0]
            field_simp; ring
          · split_ifs <;> try omega
            have hp0 : r ^ (j1.val + 1) = r ^ (j1.val - 1) * r ^ 2 := by
              have : j1.val + 1 = (j1.val - 1) + 2 := by omega
              rw [this, pow_add]
            have hp2 : r ^ (j1.val + 1 + 1) = r ^ (j1.val - 1) * r ^ 3 := by
              have : j1.val + 1 + 1 = (j1.val - 1) + 3 := by omega
              rw [this, pow_add]
            simp only [zero_add]
            rw [hp0, hp2]
            field_simp; ring
          · split_ifs <;> try omega
            have hp0 : r ^ (j1.val + 1) = r ^ (j1.val - 1) * r ^ 2 := by
              have : j1.val + 1 = (j1.val - 1) + 2 := by omega
              rw [this, pow_add]
            have hp1 : r ^ (j1.val - 1 + 1) = r ^ (j1.val - 1) * r := by
              rw [pow_succ]
            simp only [zero_add, add_zero]
            rw [hp0, hp1]
            field_simp; ring
      | some v0 =>
          rcases v0 with ⟨i0, j0⟩
          by_cases hi : i1 = i0
          · subst hi
            by_cases hj : j1 = j0
            · subst hj
              simp only [↓reduceIte, starWStar, starGStar, starDist, sub_self, Int.natAbs_zero, pow_zero, mul_one]
              by_cases h0 : j1.val = 0 <;> by_cases h1 : j1.val + 1 < L i1 - 1
              · split_ifs <;> try omega
                simp only [h0]
                field_simp; ring
              · split_ifs <;> try omega
                simp only [h0]
                field_simp; ring
              · split_ifs <;> try omega
                have hna1 : Int.natAbs (((j1.val - 1 : ℕ) : ℤ) - (j1.val : ℤ)) = 1 := by omega
                have hna2 : Int.natAbs (((j1.val + 1 : ℕ) : ℤ) - (j1.val : ℤ)) = 1 := by omega
                simp only [hna1, hna2, pow_one]
                field_simp; ring
              · split_ifs <;> try omega
                have hna1 : Int.natAbs (((j1.val - 1 : ℕ) : ℤ) - (j1.val : ℤ)) = 1 := by omega
                simp only [hna1, pow_one]
                field_simp; ring
            · have hne : (some ⟨i1, j1⟩ : StarVertex L) ≠ some ⟨i1, j0⟩ := by
                intro h; apply hj; injection h with h'; exact eq_of_heq (Sigma.ext_iff.mp h').2
              have hjne : j1.val ≠ j0.val := fun h => hj (Fin.ext h)
              simp only [hne, ↓reduceIte, starWStar, starGStar, starDist]
              rcases lt_or_gt_of_ne hjne with hlt | hgt
              · -- j1.val < j0.val, so j1.val + 1 < L i1 - 1 automatically
                have h1 : j1.val + 1 < L i1 - 1 := by have := j0.isLt; omega
                have hd_cur : Int.natAbs ((j1.val : ℤ) - (j0.val : ℤ)) = j0.val - j1.val :=
                  natAbs_sub_eq_right hlt.le
                have hd_hi : Int.natAbs (((j1.val + 1 : ℕ) : ℤ) - (j0.val : ℤ)) = j0.val - (j1.val + 1) :=
                  natAbs_sub_eq_right hlt
                by_cases h0 : j1.val = 0
                · split_ifs <;> try omega
                  simp only [h0, zero_add] at hd_cur hd_hi ⊢
                  rw [hd_cur, hd_hi]
                  simp only [Nat.sub_zero]
                  have hp1' : r ^ j0.val = r ^ (j0.val - 1) * r := by
                    have : j0.val = (j0.val - 1) + 1 := by omega
                    conv_lhs => rw [this, pow_add, pow_one]
                  have hp2' : r ^ (j0.val + 1) = r ^ (j0.val - 1) * r ^ 2 := by
                    have : j0.val + 1 = (j0.val - 1) + 2 := by omega
                    conv_lhs => rw [this, pow_add]
                  rw [hp1', hp2']
                  field_simp; ring
                · split_ifs <;> try omega
                  have hd_lo : Int.natAbs (((j1.val - 1 : ℕ) : ℤ) - (j0.val : ℤ)) = j0.val - (j1.val - 1) :=
                    natAbs_sub_eq_right (by omega)
                  rw [hd_cur, hd_hi, hd_lo]
                  have hp0 : r ^ (j0.val - (j1.val - 1)) = r ^ (j0.val - (j1.val + 1)) * r ^ 2 := by
                    have : j0.val - (j1.val - 1) = (j0.val - (j1.val + 1)) + 2 := by omega
                    rw [this, pow_add]
                  have hp1 : r ^ (j0.val - j1.val) = r ^ (j0.val - (j1.val + 1)) * r := by
                    have : j0.val - j1.val = (j0.val - (j1.val + 1)) + 1 := by omega
                    rw [this, pow_add, pow_one]
                  rw [hp0, hp1]
                  field_simp; ring
              · -- j0.val < j1.val, so 0 < j1.val automatically
                have hpos0 : 0 < j1.val := by omega
                have hnot0 : j1.val ≠ 0 := by omega
                have hd_cur : Int.natAbs ((j1.val : ℤ) - (j0.val : ℤ)) = j1.val - j0.val :=
                  natAbs_sub_eq_left hgt.le
                have hd_lo : Int.natAbs (((j1.val - 1 : ℕ) : ℤ) - (j0.val : ℤ)) = (j1.val - 1) - j0.val :=
                  natAbs_sub_eq_left (by omega)
                by_cases h1 : j1.val + 1 < L i1 - 1
                · have hd_hi : Int.natAbs (((j1.val + 1 : ℕ) : ℤ) - (j0.val : ℤ)) = (j1.val + 1) - j0.val :=
                    natAbs_sub_eq_left (by omega)
                  split_ifs <;> try omega
                  rw [hd_cur, hd_lo, hd_hi]
                  have hp1 : r ^ (j1.val - j0.val) = r ^ ((j1.val - 1) - j0.val) * r := by
                    have : j1.val - j0.val = ((j1.val - 1) - j0.val) + 1 := by omega
                    rw [this, pow_add, pow_one]
                  have hp2 : r ^ ((j1.val + 1) - j0.val) = r ^ ((j1.val - 1) - j0.val) * r ^ 2 := by
                    have : (j1.val + 1) - j0.val = ((j1.val - 1) - j0.val) + 2 := by omega
                    rw [this, pow_add]
                  rw [hp1, hp2]
                  field_simp; ring
                · split_ifs <;> try omega
                  rw [hd_cur, hd_lo]
                  have hp1 : r ^ (j1.val - j0.val) = r ^ ((j1.val - 1) - j0.val) * r := by
                    have : j1.val - j0.val = ((j1.val - 1) - j0.val) + 1 := by omega
                    rw [this, pow_add, pow_one]
                  rw [hp1]
                  field_simp; ring
          · -- i1 ≠ i0
            have hne : (some ⟨i1, j1⟩ : StarVertex L) ≠ some ⟨i0, j0⟩ := by
              intro h; apply hi; injection h with h'; exact (Sigma.ext_iff.mp h').1
            simp only [hne, ↓reduceIte, starWStar, starGStar, starDist, hi]
            by_cases h0 : j1.val = 0 <;> by_cases h1 : j1.val + 1 < L i1 - 1
            · split_ifs <;> try omega
              simp only [h0, zero_add]
              have hp1 : r ^ (j0.val + 2) = r ^ (j0.val + 1) * r := by rw [pow_succ]
              have hp2 : r ^ (1 + j0.val + 2) = r ^ (j0.val + 1) * r ^ 2 := by
                have : 1 + j0.val + 2 = (j0.val + 1) + 2 := by omega
                rw [this, pow_add]
              rw [hp1, hp2]
              field_simp; ring
            · split_ifs <;> try omega
              simp only [h0, zero_add]
              have hp1 : r ^ (j0.val + 2) = r ^ (j0.val + 1) * r := by rw [pow_succ]
              rw [hp1]
              field_simp; ring
            · split_ifs <;> try omega
              have hp1 : r ^ (j1.val + j0.val + 2) = r ^ ((j1.val - 1) + j0.val + 2) * r := by
                have : j1.val + j0.val + 2 = ((j1.val - 1) + j0.val + 2) + 1 := by omega
                rw [this, pow_add, pow_one]
              have hp2 : r ^ (j1.val + 1 + j0.val + 2) = r ^ ((j1.val - 1) + j0.val + 2) * r ^ 2 := by
                have : j1.val + 1 + j0.val + 2 = ((j1.val - 1) + j0.val + 2) + 2 := by omega
                rw [this, pow_add]
              rw [hp1, hp2]
              field_simp; ring
            · split_ifs <;> try omega
              have hp1 : r ^ (j1.val + j0.val + 2) = r ^ ((j1.val - 1) + j0.val + 2) * r := by
                have : j1.val + j0.val + 2 = ((j1.val - 1) + j0.val + 2) + 1 := by omega
                rw [this, pow_add, pow_one]
              rw [hp1]
              field_simp; ring

theorem budget_threshold_identity (k : ℕ) (hk : 2 ≤ k) (L : Fin k → ℕ)
    (hL : ∀ i, 2 ≤ L i) :
    starBudget L (1 / ((k : ℝ) - 1)) = starThreshold k L := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  unfold starBudget starThreshold
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hhub : starWStar L (1 / ((k : ℝ) - 1)) none = 0 := by
    unfold starWStar
    field_simp
    ring
  rw [hhub, zero_add]
  have heach :
      ∀ i : Fin k,
        ∑ j : Fin (L i - 1), starWStar L (1 / ((k : ℝ) - 1)) (some ⟨i, j⟩) =
          ((L i : ℝ) - 2) * ((k : ℝ) - 2) ^ 2 / ((k : ℝ) - 1) + ((k : ℝ) - 3) := by
    intro i
    have hi2 : 2 ≤ L i := hL i
    dsimp only [starWStar]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      if j + 1 < L i - 1 then 1 / (1 / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) - 2 else 1 / (1 / ((k : ℝ) - 1)) - 2)]
    have hm_eq : (L i - 2) + 1 = L i - 1 := by omega
    have hsplit_sum := Finset.sum_range_succ (fun j =>
      if j + 1 < L i - 1 then 1 / (1 / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) - 2 else 1 / (1 / ((k : ℝ) - 1)) - 2) (L i - 2)
    rw [hm_eq] at hsplit_sum
    rw [hsplit_sum]
    have hprefix :
        ∑ j ∈ Finset.range (L i - 2),
          (if j + 1 < L i - 1 then 1 / (1 / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) - 2 else 1 / (1 / ((k : ℝ) - 1)) - 2) =
          ((L i : ℝ) - 2) * ((k : ℝ) - 2) ^ 2 / ((k : ℝ) - 1) := by
      have hcongr :
          ∑ j ∈ Finset.range (L i - 2),
            (if j + 1 < L i - 1 then 1 / (1 / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) - 2 else 1 / (1 / ((k : ℝ) - 1)) - 2) =
            ∑ _j ∈ Finset.range (L i - 2), ((k : ℝ) - 2) ^ 2 / ((k : ℝ) - 1) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjlt : j < L i - 2 := Finset.mem_range.mp hj
        have hif : j + 1 < L i - 1 := by omega
        simp only [hif, ↓reduceIte]
        field_simp
        ring
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hi2,
        Nat.cast_ofNat]
      ring
    have hlast :
        (if L i - 1 < L i - 1 then 1 / (1 / ((k : ℝ) - 1)) + 1 / ((k : ℝ) - 1) - 2 else 1 / (1 / ((k : ℝ) - 1)) - 2) =
          (k : ℝ) - 3 := by
      have hnot : ¬(L i - 1 < L i - 1) := Nat.lt_irrefl (L i - 1)
      simp only [hnot, ↓reduceIte]
      field_simp
      ring
    rw [hprefix, hlast]
  simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_assoc]
  rw [← Finset.sum_mul]

theorem variational_minimax_lower_bound (N : ℕ) (hN : 0 < N) (b w w_star : Fin N → ℝ)
    (A A_star G G_star : Fin N → Fin N → ℝ) (d S : ℝ)
    (hb : ∀ i, 0 < b i)
    (hA_symm : ∀ u v, A u v = A v u)
    (hA_psd : ∀ x : Fin N → ℝ, 0 ≤ ∑ u, ∑ v, x u * A u v * x v)
    (hAG : ∀ i j, ∑ m, A i m * G m j = if i = j then 1 else 0)
    (hA_diff : ∀ u v, A u v = A_star u v + if u = v then w u - w_star u else 0)
    (hAG_star : ∀ i j, ∑ m, A_star i m * G_star m j = if i = j then 1 else 0)
    (hG_star_symm : ∀ u v, G_star u v = G_star v u)
    (hG_star_diag : ∀ i, G_star i i = d)
    (hquad_const : ∀ m, ∑ i, b i * (G_star i m) ^ 2 = d ^ 2)
    (hbudget : ∑ m, w m ≤ ∑ m, w_star m)
    (hS : ∀ i, G i i ≤ S) :
    d ≤ S := by
  have hpointwise : ∀ i : Fin N, d - ∑ u, (G_star i u) ^ 2 * (w u - w_star u) ≤ G i i := by
    intro i
    let x : Fin N → ℝ := fun u => G u i - G_star u i
    have hq : 0 ≤ ∑ u, ∑ v, x u * A u v * x v := hA_psd x
    have hG_A_G : ∑ u, ∑ v, G u i * A u v * G v i = G i i := by
      have h1 : ∀ u, ∑ v, G u i * A u v * G v i = G u i * ∑ v, A u v * G v i := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _; ring
      simp_rw [h1, hAG]
      simp
    have hG_A_Gs : ∑ u, ∑ v, G u i * A u v * G_star v i = G_star i i := by
      have h1 : ∀ u, ∑ v, G u i * A u v * G_star v i = (∑ v, A u v * G_star v i) * G u i := by
        intro u
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro v _; ring
      have h2 : ∑ u, (∑ v, A u v * G_star v i) * G u i =
          ∑ v, G_star v i * ∑ u, A v u * G u i := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro u _
        rw [hA_symm u v]
        ring
      simp_rw [h1]
      rw [h2]
      simp_rw [hAG]
      simp
    have hGs_A_G : ∑ u, ∑ v, G_star u i * A u v * G v i = G_star i i := by
      have h1 : ∀ u, ∑ v, G_star u i * A u v * G v i = G_star u i * ∑ v, A u v * G v i := by
        intro u
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _; ring
      simp_rw [h1, hAG]
      simp
    have hGs_A_Gs :
        ∑ u, ∑ v, G_star u i * A u v * G_star v i =
          G_star i i + ∑ u, (G_star i u) ^ 2 * (w u - w_star u) := by
      have h1 : ∀ u v, G_star u i * A u v * G_star v i =
          G_star u i * A_star u v * G_star v i +
          (if u = v then (G_star i u) ^ 2 * (w u - w_star u) else 0) := by
        intro u v
        rw [hA_diff u v]
        by_cases huv : u = v
        · subst huv
          rw [hG_star_symm u i]
          simp only [↓reduceIte]
          ring
        · simp [huv]
      simp_rw [h1, Finset.sum_add_distrib]
      have hleft : ∑ u, ∑ v, G_star u i * A_star u v * G_star v i = G_star i i := by
        have ha : ∀ u, ∑ v, G_star u i * A_star u v * G_star v i =
            G_star u i * ∑ v, A_star u v * G_star v i := by
          intro u
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro v _; ring
        simp_rw [ha, hAG_star]
        simp
      have hright :
          ∑ u, ∑ v, (if u = v then (G_star i u) ^ 2 * (w u - w_star u) else 0) =
            ∑ u, (G_star i u) ^ 2 * (w u - w_star u) := by
        refine Finset.sum_congr rfl ?_
        intro u _
        simp
      rw [hleft, hright]
    have hexpand :
        ∑ u, ∑ v, x u * A u v * x v =
          G i i - G_star i i + ∑ u, (G_star i u) ^ 2 * (w u - w_star u) := by
      have hsplit :
          ∀ u v, x u * A u v * x v =
            (G u i * A u v * G v i - G u i * A u v * G_star v i) -
            (G_star u i * A u v * G v i - G_star u i * A u v * G_star v i) := by
        intro u v; dsimp only [x]; ring
      simp_rw [hsplit, Finset.sum_sub_distrib, hG_A_G, hG_A_Gs, hGs_A_G, hGs_A_Gs]
      ring
    rw [hexpand, hG_star_diag i] at hq
    linarith
  have hweighted :
      ∑ i, b i * d ≤ ∑ i, b i * G i i := by
    have h1 :
        ∑ i, b i * (d - ∑ u, (G_star i u) ^ 2 * (w u - w_star u)) ≤ ∑ i, b i * G i i := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact mul_le_mul_of_nonneg_left (hpointwise i) (hb i).le
    have hrewrite :
        ∑ i, b i * (d - ∑ u, (G_star i u) ^ 2 * (w u - w_star u)) =
          (∑ i, b i * d) - d ^ 2 * ∑ u, (w u - w_star u) := by
      have hcongr :
          ∀ i, b i * (d - ∑ u, (G_star i u) ^ 2 * (w u - w_star u)) =
            b i * d - ∑ u, (b i * (G_star i u) ^ 2) * (w u - w_star u) := by
        intro i
        rw [mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro u _; ring
      simp_rw [hcongr, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      have hpull :
          ∑ u, ∑ i, (b i * (G_star i u) ^ 2) * (w u - w_star u) =
            ∑ u, (∑ i, b i * (G_star i u) ^ 2) * (w u - w_star u) := by
        refine Finset.sum_congr rfl ?_
        intro u _; rw [Finset.sum_mul]
      rw [hpull]
      simp_rw [hquad_const, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib]
    have hdiff_nonpos : ∑ u, (w u - w_star u) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hterm_nonneg : 0 ≤ -(d ^ 2 * ∑ u, (w u - w_star u)) := by
      have : d ^ 2 * ∑ u, (w u - w_star u) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hdiff_nonpos
      linarith
    rw [hrewrite] at h1
    linarith
  have hupper : ∑ i, b i * G i i ≤ ∑ i, b i * S := by
    refine Finset.sum_le_sum ?_
    intro i _
    exact mul_le_mul_of_nonneg_left (hS i) (hb i).le
  have hsum_pos : 0 < ∑ i : Fin N, b i := by
    exact Finset.sum_pos (fun i _ => hb i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hprod : (∑ i, b i) * d ≤ (∑ i, b i) * S := by
    have htot := hweighted.trans hupper
    simp_rw [← Finset.sum_mul] at htot
    linarith
  exact le_of_mul_le_mul_left hprod hsum_pos

theorem hub_zero_contradiction (k : ℕ) (hk : 3 ≤ k) (r D w0 : ℝ) (t : Fin k → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hD : D = r / (1 - r ^ 2)) (hw0 : 0 < w0)
    (ht0 : ∀ i, 0 ≤ t i) (hschur : ∀ i, t i + D * (t i) ^ 2 ≤ D)
    (hrow : 1 / D = (k : ℝ) + w0 - ∑ i, t i) :
    r < 1 / ((k : ℝ) - 1) ∧ D < ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hti_le : ∀ i, t i ≤ r := by
    intro i
    have hi := hschur i
    rw [hD] at hi
    have hmul : (1 - r ^ 2) * t i + r * (t i) ^ 2 ≤ r := by
      have h1 := mul_le_mul_of_nonneg_left hi h1r2_pos.le
      have h2 : (1 - r ^ 2) * (t i + r / (1 - r ^ 2) * (t i) ^ 2) =
          (1 - r ^ 2) * t i + r * (t i) ^ 2 := by
        field_simp [h1r2_pos.ne']
      have h3 : (1 - r ^ 2) * (r / (1 - r ^ 2)) = r := by
        field_simp [h1r2_pos.ne']
      linarith
    have hfac : (t i - r) * (r * t i + 1) ≤ 0 := by linarith
    have hpos : 0 < r * t i + 1 := by nlinarith [ht0 i]
    have hle0 : t i - r ≤ 0 := nonpos_of_mul_nonpos_left hfac hpos
    linarith
  have hsum_le : ∑ i, t i ≤ (k : ℝ) * r := by
    calc
      ∑ i : Fin k, t i ≤ ∑ _i : Fin k, r := Finset.sum_le_sum (fun i _ => hti_le i)
      _ = (k : ℝ) * r := by simp [Finset.sum_const, nsmul_eq_mul]
  have hinvD : 1 / D = (1 - r ^ 2) / r := by
    rw [hD]
    field_simp [hr0.ne', h1r2_pos.ne']
  have hstrict : (k : ℝ) * (1 - r) < (1 - r ^ 2) / r := by
    linarith
  have hr_lt : r < 1 / ((k : ℝ) - 1) := by
    have h1 : (k : ℝ) * r * (1 - r) < 1 - r ^ 2 := by
      have := mul_lt_mul_of_pos_right hstrict hr0
      have hsimp : (1 - r ^ 2) / r * r = 1 - r ^ 2 := by field_simp [hr0.ne']
      linarith
    have h2 : (1 - r) * ((k : ℝ) * r - (1 + r)) < 0 := by nlinarith
    have h3 : (k : ℝ) * r - (1 + r) < 0 :=
      neg_of_mul_neg_right h2 h1r_pos.le
    have h4 : ((k : ℝ) - 1) * r < 1 := by linarith
    exact (lt_div_iff₀' hk1_pos).mpr h4
  refine ⟨hr_lt, ?_⟩
  let r0 : ℝ := 1 / ((k : ℝ) - 1)
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt1 : r0 < 1 := by
    dsimp only [r0]
    rw [div_lt_one hk1_pos]
    linarith
  have h1r0_pos : 0 < 1 - r0 ^ 2 := by nlinarith
  have hD0 : r0 / (1 - r0 ^ 2) = ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) := by
    dsimp only [r0]
    field_simp [hk1_pos.ne', hk2_pos.ne', hk_pos.ne']
    rw [show (k : ℝ) * ((k : ℝ) - 2) = ((k : ℝ) - 1) ^ 2 - 1 by ring]
    exact div_self (by nlinarith)
  rw [hD, ← hD0, div_lt_div_iff₀ h1r2_pos h1r0_pos]
  have hdiff : 0 < (r0 - r) * (1 + r * r0) := by
    have : 0 < r0 - r := by linarith
    have : 0 < 1 + r * r0 := by nlinarith
    positivity
  linarith

end

end StarTreeGreenMinimax
