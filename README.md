# Sharp Nonadaptive Query Bounds for Shared-Bit Reconstruction

**Preprint (2026)** · **FGK** · *Not peer reviewed*

- [English full paper (PDF)](paper/FGK-en.pdf)
- [中文完整版论文 (PDF)](paper/FGK-zh.pdf)
- [Lean 4 core verification](lean/SharedBitReconstruction.lean)

## Abstract

Each of at most $m$ independent bits is shared by an unknown subset of $n$ labelled sites. A query partitions the sites into three classes. Each bit contributes $0$, $2$ or $8/3$ according to the number of classes it meets, and only the sum is observed. For fixed $m \ge 2$, this note determines the minimum number of nonadaptive queries needed for exact reconstruction up to an additive $O_m(n^{k-1})$ term, where $k = 1 + \lfloor \log_2 m \rfloor$. The leading coefficient of $\binom{n}{k}$ is usually $1/2$ and rises to $2/3$ when $m = 2^k - 1$. The lower bound comes from alternating families of sets; the upper bound groups candidate sets with equal element sums and rules out collisions via a triangular matrix rank argument. When queries may be chosen adaptively, the optimal worst-case number is $\Theta_m(n)$.

## Main Result

For fixed $m \ge 2$ and $k = 1 + \lfloor \log_2 m \rfloor$, as $n \to \infty$,

$$Q_m(n) = a_m \binom{n}{k} + O_m(n^{k-1}), \qquad
a_m = \begin{cases} 1/2, & 2^{k-1} \le m \le 2^k - 2, \\ 2/3, & m = 2^k - 1. \end{cases}$$

## What the Lean 4 File Checks

`lean/SharedBitReconstruction.lean` is self-contained (no Mathlib) and contains no `sorry`. It verifies the core algebraic and arithmetic steps of the paper:

1. The inversion identity at $d = 8/3$ (Section 2) and the $d = 3$, $m = 3$ counterexample.
2. The inclusion–exclusion coefficient identity behind the lower bound (Section 3).
3. The triangular matrix rank contradictions for both cases $s = 2$ and $s = 3$ (Section 5).
4. The two-bit linear remainder constraint $2b + a \le 4$ for $n > 6$ (Section 6).

The formalization covers these specific lemmas; it does not formalize the full combinatorial arguments.

## Verify the Lean 4 Code

Requires [Lean 4](https://leanprover.github.io/) (toolchain pinned in `lean/lean-toolchain`; tested with `leanprover/lean4:v4.14.0`):

```bash
lean lean/SharedBitReconstruction.lean
```

The same command runs in CI (`.github/workflows/lean.yml`) on every push.

## Repository Layout

```text
.
├── README.md
├── LICENSE                            # CC BY 4.0
├── CITATION.cff
├── .github/workflows/lean.yml         # CI: compiles the Lean file on every push
├── paper/
│   ├── FGK-en.pdf                     # English full paper
│   └── FGK-zh.pdf                     # 中文完整版论文
└── lean/
    ├── lean-toolchain
    └── SharedBitReconstruction.lean
```

## Cite

If you use this work, please cite it as described in [`CITATION.cff`](CITATION.cff) (GitHub's *Cite this repository* button reads it).

## License

Text and PDFs: [CC BY 4.0](LICENSE). The Lean source is part of the same release.
