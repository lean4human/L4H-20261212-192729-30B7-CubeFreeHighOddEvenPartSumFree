import Mathlib

def ProjectiveCubeFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ¬ ∃ x y z : G, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧ x + z ∈ A ∧
    y + z ∈ A ∧ x + y + z ∈ A

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) [NeZero m], 4 ∣ m → ¬ 3 ∣ m →
    ∀ A : Finset (ZMod m), ProjectiveCubeFree A →
      3 * m < 8 * (A.filter fun x => x.val % 2 = 1).card →
      let evenPart := A.filter fun x => x.val % 2 = 0
      ∀ x ∈ evenPart, ∀ y ∈ evenPart, x + y ∉ evenPart
