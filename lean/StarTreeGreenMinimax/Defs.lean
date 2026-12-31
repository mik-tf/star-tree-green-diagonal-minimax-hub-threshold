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

end

end StarTreeGreenMinimax
