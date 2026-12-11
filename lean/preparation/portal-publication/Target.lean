import Mathlib

def wishpool_target_prop : Prop :=
  let alignedSum := fun a b c : ℕ =>
    let shortest := min a (min b c)
    Finset.sum (Finset.range (shortest + 1)) (fun j =>
      Nat.choose a ((a - shortest) / 2 + j) *
      Nat.choose b ((b - shortest) / 2 + j) *
      Nat.choose c ((c - shortest) / 2 + j))
  let contract := fun parity length : ℕ =>
    if length % 2 = parity then length - 1 else length
  let zeroChoices := fun parity length : ℕ =>
    if length % 2 = parity then length else 1
  let contractedCount := fun parity a b c : ℕ =>
    zeroChoices parity a * zeroChoices parity b * zeroChoices parity c *
      alignedSum (contract parity a) (contract parity b) (contract parity c)
  let oddCycleCount := fun length : ℕ =>
    length * Nat.choose (length - 1) ((length - 1) / 2)
  let benchmark := fun n : ℕ =>
    let k := (n + 1) / 2
    let cycleProduct :=
      if k % 2 = 0 then oddCycleCount (k + 1) * oddCycleCount (k - 1)
      else oddCycleCount k * oddCycleCount k
    if n % 2 = 0 then 2 * cycleProduct else cycleProduct
  ∀ n a b c : ℕ, 3 ≤ n → 0 < a → 0 < b → 0 < c →
    a + b + c = n + 1 → (a % 2 ≠ b % 2 ∨ b % 2 ≠ c % 2) →
    contractedCount 0 a b c + contractedCount 1 a b c ≤ benchmark n
