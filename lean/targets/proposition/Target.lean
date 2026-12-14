import Mathlib

def erdos261InfiniteRepresentation (x : ℚ) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ (∀ k, 1 ≤ a k) ∧
    Summable (fun k => (a k : ℚ) / (2 : ℚ)^(a k)) ∧
    x = ∑' k, (a k : ℚ) / (2 : ℚ)^(a k)

def wishpool_target_prop : Prop :=
  ∃ x : ℚ, 2 ≤ Cardinal.mk {a : ℕ → ℕ // erdos261InfiniteRepresentation x a}
