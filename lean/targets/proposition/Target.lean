import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.SetTheory.Cardinal.Finite

def StableVertices {V : Type} (D : Digraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ D.Adj x y

def ReachesUnion {V : Type} (D : Digraph V) {k : ℕ}
    (color : V → V → Fin k) (n : ℕ) : Prop :=
  ∃ I : Fin n → Set V, (∀ i, StableVertices D (I i)) ∧
    ∀ x : V, (∃ i, x ∈ I i) ∨
      ∃ i, ∃ y ∈ I i, ∃ c : Fin k,
        Relation.TransGen (fun u v => D.Adj u v ∧ color u v = c) x y

def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 0 < k → ∀ a : ℕ, ∃ n : ℕ, ∀ (V : Type) [Fintype V]
    (D : Digraph V) (color : V → V → Fin k),
    (∀ S : Set V, StableVertices D S → Nat.card S ≤ a) →
      ReachesUnion D color n
