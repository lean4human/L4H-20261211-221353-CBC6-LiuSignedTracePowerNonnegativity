import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 0 < n → 3 ≤ k →
  ∀ (ψ : (Fin n → Fin 2) → ℂ), Finset.univ.sum (fun w => ‖ψ w‖ ^ 2) = 1 →
  ∀ (z : Fin n → Fin 2),
  let signedTracePower (subsystem : Finset (Fin n)) : ℝ :=
    let tracePower : ℝ :=
      if subsystem = ∅ then 1 else
        let combine (x : ↥subsystem → Fin 2)
            (y : {i : Fin n // i ∉ subsystem} → Fin 2) (i : Fin n) : Fin 2 :=
          if h : i ∈ subsystem then x ⟨i, h⟩ else y ⟨i, h⟩
        let reduced : Matrix (↥subsystem → Fin 2) (↥subsystem → Fin 2) ℂ :=
          fun row column =>
            Finset.univ.sum (fun y => ψ (combine row y) * star (ψ (combine column y)))
        (Matrix.trace (reduced ^ k)).re
    (-1 : ℝ) ^ (subsystem.sum (fun i => (z i).val)) * tracePower
  0 ≤ ((Finset.univ : Finset (Fin n)).powerset.sum signedTracePower) / (2 : ℝ) ^ n
