import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

def ZhanLongest.sharpGraph (k : ℕ) (hk : 2 ≤ k) (added : Bool) :
    SimpleGraph (Fin k ⊕ Fin (2 * k + 1)) :=
  let underlying := completeBipartiteGraph (Fin k) (Fin (2 * k + 1))
  if added then
    underlying ⊔ SimpleGraph.edge (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩)
  else underlying

def ZhanLongest.smallPart (k : ℕ) : Finset (Fin k ⊕ Fin (2 * k + 1)) :=
  Finset.univ.image Sum.inl

def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (added : Bool),
    let G := ZhanLongest.sharpGraph k hk added
    (∀ (u v : Fin k ⊕ Fin (2 * k + 1)) (P : G.Walk u v),
      P.IsPath →
      P.support.toFinset.card ≤ 2 * (P.support.toFinset ∩ ZhanLongest.smallPart k).card + 1) ∧
    (∀ (v : Fin k ⊕ Fin (2 * k + 1)) (C : G.Walk v v),
      C.IsCycle →
      C.support.toFinset.card ≤ 2 * (C.support.toFinset ∩ ZhanLongest.smallPart k).card)
