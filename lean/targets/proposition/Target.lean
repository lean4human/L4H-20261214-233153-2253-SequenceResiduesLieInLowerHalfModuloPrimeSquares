import Mathlib

def wishpool_target_prop : Prop :=
  ∃ a : ℕ → ℕ,
    a 0 = 0 ∧
    StrictMono a ∧
    ∀ i : ℕ, 1 ≤ i →
      ∀ p : ℕ, Nat.Prime p →
        let r := a i % (p ^ 2)
        1 ≤ r ∧ 2 * r < p ^ 2
