import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: BinaryEntropy]
noncomputable def BinaryEntropy (p : ℝ) : ℝ :=
-- BODY
  -p * Real.log p - (1 - p) * Real.log (1 - p)

end EntropyMethodsFormalization
