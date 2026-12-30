# JSP-000780: Higher-Powerful Additive Triples $a + b = c$ (Lean 4)

Formal Lean 4 proof of the finiteness theorem for **`JSP-000780`** (Erdős, 1976): for every $k \ge 4$, there are only finitely many coprime $k$-full positive integer triples $(a, b, c)$ satisfying $a + b = c$.

> **Scope note:** This proves finiteness (with an explicit computable upper bound $c \le K(3)^{16}$) for all $k \ge 4$. It does not rule out the existence of isolated solutions below $K(3)^{16}$.

## Architecture

- **`Jsp000780Core.lean`** (original): proves $\operatorname{rad}(abc)^4 \le c^3$ for all coprime $k$-full triples ($k \ge 4$), deduces the explicit bound $c \le K(3)^{16}$ from `NatAt (1/4) (K 3)`, and proves `(KFullAdditiveTriples k).Finite` for all $k \ge 4$ from `AbcVojtaHyperbolicity.AbcQEff`.
- **`Jsp000780Closure.lean`**: instantiates `jsp_000780_of_abcQEff` with `AbcNumberFields.abcQEff` from [`constantterm/gln`](https://github.com/constantterm/gln) (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, Apache-2.0) in Lean 4 (`v4.34.1`).

## Verification

Compiled against `constantterm/gln@9924a353b78b2920c20fdf585ae0e302d6206451` (`lake build Jsp000780Closure`, exit code 0, zero errors, zero warnings, zero `sorry`/`admit`/custom axioms):

```text
'Jsp000780Closure.jsp_000780_kfull_additive_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Attribution & License

Licensed under the Apache License, Version 2.0 (see `LICENSE` and `NOTICE`). Upstream effective *abc* (`AbcNumberFields.abcQEff`) is imported from [`constantterm/gln`](https://github.com/constantterm/gln) under Apache-2.0.
