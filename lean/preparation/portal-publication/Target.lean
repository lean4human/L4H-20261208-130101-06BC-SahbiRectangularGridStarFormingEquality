import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod

/-- The Cartesian product of the paths on m and n vertices. -/
def SahbiGrid.grid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  (SimpleGraph.pathGraph m).boxProd (SimpleGraph.pathGraph n)

instance SahbiGrid.decAdj (m n : ℕ) : DecidableRel (SahbiGrid.grid m n).Adj :=
  fun u v => decidable_of_iff
    (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
     ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1))
    (by simp only [SahbiGrid.grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])

/- The following definitions follow TrureTuring's StarForming.Foundations.Invariants
   at 6a8f937d37846efcc7c664305f7b5038f5239c57. -/

/-- Every selected vertex has fewer than k selected neighbours. -/
def SahbiGrid.IsKIndependent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (I : Finset V) : Prop :=
  ∀ v ∈ I, (I.filter (G.Adj v)).card < k

instance SahbiGrid.decIsKIndependent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (I : Finset V) :
    Decidable (SahbiGrid.IsKIndependent G k I) :=
  inferInstanceAs (Decidable (∀ v ∈ I, (I.filter (G.Adj v)).card < k))

/-- Maximum cardinality of a k-independent set. -/
def SahbiGrid.beta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.powerset.filter (SahbiGrid.IsKIndependent G k)).sup Finset.card

/-- Each outside vertex lies in a k-leaf star in the graph induced by
the selection and that vertex. The star may have edges between its leaves in G. -/
def SahbiGrid.IsStarForming {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ (c : V) (L : Finset V), L.card = k ∧ c ∉ L ∧
    insert c L ⊆ insert v S ∧ (∀ ℓ ∈ L, G.Adj c ℓ) ∧ v ∈ insert c L

/-- Inclusion-minimality among k-star-forming sets. -/
def SahbiGrid.IsMinimalStarForming {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S : Finset V) : Prop :=
  SahbiGrid.IsStarForming G k S ∧
    ∀ T : Finset V, T ⊂ S → ¬ SahbiGrid.IsStarForming G k T

/-- Maximum cardinality of an inclusion-minimal k-star-forming set. -/
noncomputable def SahbiGrid.SF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (SahbiGrid.IsMinimalStarForming G k)).sup
    Finset.card

/-- Sahbi, arXiv:2610.03785v2, Conjecture 8.4 and the equality in Problem 9.5. -/
def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    SahbiGrid.beta (SahbiGrid.grid m n) 2 = SahbiGrid.SF (SahbiGrid.grid m n) 2
