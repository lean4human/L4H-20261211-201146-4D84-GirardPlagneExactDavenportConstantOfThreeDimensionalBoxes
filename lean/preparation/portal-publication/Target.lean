import Mathlib

def wishpool_target_prop : Prop :=
  let total : ((Fin 3 → ℤ) →₀ ℕ) → (Fin 3 → ℤ) :=
    fun terms => terms.sum (fun v multiplicity => (multiplicity : ℤ) • v)
  let lengths : ℤ → Set ℤ := fun m =>
    {length | ∃ terms : (Fin 3 → ℤ) →₀ ℕ,
      (∀ v ∈ terms.support, ∀ i : Fin 3, |v i| ≤ m) ∧
      terms ≠ 0 ∧
      total terms = 0 ∧
      (∀ subterms : (Fin 3 → ℤ) →₀ ℕ,
        (∀ v : Fin 3 → ℤ, subterms v ≤ terms v) →
        subterms ≠ 0 →
        subterms ≠ terms →
        total subterms ≠ 0) ∧
      length = terms.sum (fun _ multiplicity => (multiplicity : ℤ))}
  ∀ m : ℤ, 2 ≤ m →
    IsGreatest (lengths m)
      (if m % 2 = 1 then 16 * m ^ 3 - 16 * m ^ 2 + 10 * m - 2
       else 16 * m ^ 3 - 16 * m ^ 2 + 8 * m - 1)
