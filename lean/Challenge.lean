import Mathlib

namespace StarTreeGreenMinimax

open Finset

noncomputable section

abbrev StarVertex {k : ℕ} (L : Fin k → ℕ) : Type :=
  Option (Σ i : Fin k, Fin (L i - 1))

def starDist {k : ℕ} (L : Fin k → ℕ) (u v : StarVertex L) : ℕ :=
  match u, v with
  | none, none => 0
  | none, some ⟨_, j⟩ => j.val + 1
  | some ⟨_, j⟩, none => j.val + 1
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      if i₁ = i₂ then Int.natAbs ((j₁.val : ℤ) - (j₂.val : ℤ)) else j₁.val + j₂.val + 2

def starDegInt {k : ℕ} (L : Fin k → ℕ) (u : StarVertex L) : ℕ :=
  match u with
  | none => k
  | some ⟨i, j⟩ => if j.val + 1 < L i - 1 then 2 else 1

def starAdjB {k : ℕ} (L : Fin k → ℕ) (u v : StarVertex L) : Bool :=
  match u, v with
  | none, none => false
  | none, some ⟨_, j⟩ => decide (j.val = 0)
  | some ⟨_, j⟩, none => decide (j.val = 0)
  | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      decide (i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val))

def starMultiplier {k : ℕ} (L : Fin k → ℕ) (r : ℝ) (u : StarVertex L) : ℝ :=
  1 - (starDegInt L u : ℝ) * (r ^ 2 / (1 + r ^ 2))

def starWStar {k : ℕ} (L : Fin k → ℕ) (r : ℝ) (u : StarVertex L) : ℝ :=
  match u with
  | none => 1 / r + ((k : ℝ) - 1) * r - (k : ℝ)
  | some ⟨i, j⟩ => if j.val + 1 < L i - 1 then 1 / r + r - 2 else 1 / r - 2

def starGStar {k : ℕ} (L : Fin k → ℕ) (r : ℝ) (u v : StarVertex L) : ℝ :=
  (r / (1 - r ^ 2)) * r ^ (starDist L u v)

def starRowMul {k : ℕ} (L : Fin k → ℕ) (r : ℝ) (u v : StarVertex L) : ℝ :=
  ((match u with | none => (k : ℝ) | some _ => 2) + starWStar L r u) * starGStar L r u v -
    ∑ n : StarVertex L, if starAdjB L u n then starGStar L r n v else 0

def starThreshold (k : ℕ) (L : Fin k → ℕ) : ℝ :=
  (∑ i : Fin k, ((L i : ℝ) - 2)) * ((k : ℝ) - 2) ^ 2 / ((k : ℝ) - 1) +
    (k : ℝ) * ((k : ℝ) - 3)

def starBudget {k : ℕ} (L : Fin k → ℕ) (r : ℝ) : ℝ :=
  ∑ u : StarVertex L, starWStar L r u

theorem tree_multiplier_positivity (k d : ℕ) (hk : 3 ≤ k) (hd : d ≤ k) (r : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / ((k : ℝ) - 1)) :
    0 < 1 - (d : ℝ) * (r ^ 2 / (1 + r ^ 2)) := by
  sorry

theorem star_telescoping_identity (k : ℕ) (L : Fin k → ℕ) (hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (hr0 : 0 < r) (v : StarVertex L) :
    ∑ u : StarVertex L, starMultiplier L r u * r ^ (2 * starDist L u v) = 1 := by
  sorry

theorem exponential_kernel_inverse (k : ℕ) (L : Fin k → ℕ) (hL : ∀ i, 2 ≤ L i)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (u v : StarVertex L) :
    starRowMul L r u v = if u = v then 1 else 0 := by
  sorry

theorem budget_threshold_identity (k : ℕ) (hk : 2 ≤ k) (L : Fin k → ℕ)
    (hL : ∀ i, 2 ≤ L i) :
    starBudget L (1 / ((k : ℝ) - 1)) = starThreshold k L := by
  sorry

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
  sorry

theorem hub_zero_contradiction (k : ℕ) (hk : 3 ≤ k) (r D w0 : ℝ) (t : Fin k → ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hD : D = r / (1 - r ^ 2)) (hw0 : 0 < w0)
    (ht0 : ∀ i, 0 ≤ t i) (hschur : ∀ i, t i + D * (t i) ^ 2 ≤ D)
    (hrow : 1 / D = (k : ℝ) + w0 - ∑ i, t i) :
    r < 1 / ((k : ℝ) - 1) ∧ D < ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) := by
  sorry

end

end StarTreeGreenMinimax
