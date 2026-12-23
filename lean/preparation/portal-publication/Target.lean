import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Topology.UnitInterval

def prismBase {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 < Fintype.card V ∧
  (∀ X : Finset V, X.card ≤ 2 → (G.induce ((X : Set V)ᶜ)).Connected) ∧
  (∀ v, G.degree v = 3) ∧
  ∃ (p : V → ℝ × ℝ) (a : G.edgeSet → C(unitInterval, ℝ × ℝ)),
    Function.Injective p ∧
    (∀ e, Function.Injective (a e) ∧ s(a e 0, a e 1) = Sym2.map p e.val) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, a e t ≠ p v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval,
      (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 → a e s ≠ a f t)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    prismBase G →
    let P := SimpleGraph.boxProd G (⊤ : SimpleGraph (Fin 2))
    ∃ x y : V × Fin 2, ∃ (C : P.Walk x x) (D : P.Walk y y),
      C.IsHamiltonianCycle ∧ D.IsHamiltonianCycle ∧
      ∀ e ∈ P.edgeSet, e ∈ D.edges ↔ e ∉ C.edges
