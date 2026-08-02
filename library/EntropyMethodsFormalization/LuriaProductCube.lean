import EntropyMethodsFormalization.Preamble

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCube]
abbrev LuriaProductCube (V : Type u) [Fintype V] :=
-- BODY
  { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 }

end EntropyMethodsFormalization
