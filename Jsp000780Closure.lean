import AbcConjecture.NumberFields.Effective.Main
import Jsp000780Core

namespace Jsp000780Closure

open AbcVojtaHyperbolicity Jsp000780Core

/-- JSP-000780 (higher-powerful additive relation, finiteness for all `k ≥ 4`):
    For every `k ≥ 4`, there are only finitely many coprime `k`-full positive integer
    triples `(a, b, c)` satisfying `a + b = c`.
    Derived unconditionally as a direct corollary of `AbcNumberFields.abcQEff`. -/
theorem jsp_000780_kfull_additive_finite :
    ∀ k ≥ 4, (KFullAdditiveTriples k).Finite :=
  jsp_000780_of_abcQEff AbcNumberFields.abcQEff

#print axioms jsp_000780_kfull_additive_finite

end Jsp000780Closure
