# Elementary Functions and Thresholds of Non-Elementarity in Picard Iteration (MathOverflow 484201)

This repository contains a complete, self-contained Lean 4 / Mathlib formalization resolving Question 2 and developing a systematic classification theory for Question 1 of [MathOverflow question 484201](https://mathoverflow.net/questions/484201) (posed by James E Hanson on December 16, 2024), together with the companion 28-page AMS paper in [`paper/mathoverflow_484201.pdf`](paper/mathoverflow_484201.pdf) ([LaTeX source](paper/mathoverflow_484201.tex)).

## Main Results

For an elementary complex-analytic vector field $f(t, y)$ near $(0, 0)$, consider the Picard sequence $\varphi_0 = 0$, $\varphi_{k+1}(t) = \int_0^t f(s, \varphi_k(s))\,ds$:

1. **Liouville's theorem and analytic-continuation soundness** (`liouville_theorem_form`, `liouville_theorem`, `isElementaryAt_isLiouvilleAt`, `isElementaryAnalytic_isLiouville`): complete first-principles characteristic-zero proof of Liouville's theorem on integration in finite terms across arbitrary algebraic, logarithmic, and exponential differential towers, together with two-sided transfer along analytic continuation into the differential field of meromorphic germs at $0$.
2. **Existence, irreversibility, and complete resolution of Question 2** (`exists_unique_picardSeq`, `picard_nonelementary_irreversible`, `question2_polynomial_prefix_irreversible`, `mathoverflow_484201_question2`, `question2_constant_linear_family`, `autonomous_threshold_two`): non-elementarity is irreversible for rational-in-$y$ and non-degenerate linear equations, and an elementary analytic $f$ satisfies $\varphi_k$ elementary for all $k < n$ with $\varphi_n$ non-elementary if and only if $n \ge 1$ (achieved for every $n \ge 1$ by both nonlinear entire and constant-linear entire families, with autonomous threshold $n = 2$ via $y' = e^{y^2}$).
3. **Autonomous affine exponential/trigonometric and constant-coefficient linear classifications** (`affine_exp_trig_classification`, `affine_trig_failure_three`, `linear_const_coeff_stability`, `linear_exp_poly_classification`): exact classification of $y' = c_0 + c_+ e^{\alpha y} + c_- e^{-\alpha y}$ (with quantized resonance jump from $n = 3$ to $n = 4$ iff $c_+ c_- = 0$ and $c_0 / (c_+ + c_-) \in \mathbb{Z}_{\ge 2}$, and failure at $n = 3$ for $y' = a + b \cos(\alpha y)$ and $y' = a + b \sin(\alpha y)$) and of $y' = P(t) e^{Q(t)} + \lambda y$ (all iterates elementary iff $\deg Q \le 1$).
4. **Variable-coefficient rational linear equations** (`linear_rational_poly_hom_elementary`, `linear_single_pole_elementary`, `linear_two_pole_parity_classification`, `linear_two_pole_rational_threshold`): universal elementarity whenever $b \in \mathbb{C}[t]$ or $a, b$ share at most one finite pole of any order; exact odd-parity dichotomy for $y' = a(t) + \frac{2t}{t^2 - 1} y$ via the dilogarithm barrier; and explicit $a_n \in \mathbb{Q}[t]$ of degree $2(n - 3)$ realizing every exact threshold $n \ge 3$.
5. **Autonomous rational logarithmic barrier, single-pole $n = 5$ witness, and generic polynomial rigidity** (`autonomous_rational_log_barrier`, `autonomous_rational_thresholds_three_four_five`, `autonomous_rational_generic_polynomial_iff`): for $y' = f(y)$ with $f \in \mathbb{C}(y)$, all $\varphi_k$ are elementary iff all $\varphi_k$ are rational; exact thresholds $n = 3, 4, 5$ occur (including the explicit single-pole $f_5(y) = \frac{189}{4394} - \frac{10092}{2197(1 - y)^2} + \frac{24389}{4394(1 - y)^3}$ with $\varphi_2, \varphi_3 \in \mathbb{Q}(t)$, logarithmic $\varphi_4$, and non-elementary $\varphi_m$ for all $m \ge 5$); and $f \in \mathbb{C}(y)$ is a polynomial iff $y' = f(y) + c$ has elementary $\varphi_4$ outside a finite set of shifts $c \in \mathbb{C}$ (sharp at $k = 4$).

## Repository Layout

- `Mathoverflow484201.lean` (7,016 lines): Complete, self-contained formalization (namespace `Mathoverflow484201`, 21 public definitions/inductives/instances and 32 exported theorems/lemmas, 2 Mathlib imports) with zero `sorry`, zero `decide` or `native_decide`, zero heartbeat overrides, and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (460 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all 32 exported theorems and lemmas via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_484201.tex`, `paper/mathoverflow_484201.pdf`: Self-contained 28-page AMS paper aligned declaration-by-declaration with `Mathoverflow484201.lean`.
- `formalization.yaml`: Machine-readable project and theorem-alignment metadata (`v0.4` schema).

## Building and Verification

Using [elan](https://github.com/leanprover/elan) with the pinned toolchain in `lean-toolchain` (`leanprover/lean4:v4.35.0-rc2`):

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License, Version 2.0](LICENSE).
