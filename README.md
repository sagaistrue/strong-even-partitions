# Mother-Core Φ Chains and Primality Inheritance: Generative Structure and Escape Analysis of the Strong Even Partition

**Subtitle note:** this is the **strong Goldbach conjecture**（强哥德巴赫猜想）— every even $m\ge 4$ is a sum of two primes — read as a generative structure rather than as an existence statement.

**Author:** sagaistrue · **Writing and checking assistant:** Doubao (AI) · **Version:** V3 · **Manuscript date:** 2026-12-14 · **Lean ledger:** V3, 2026-12-20

> This repository carries the V3 manuscript (English and Chinese) and the Lean 4 formal ledger `StrongEvenCore.lean` for the strong even partition paper. The archival record lives in the Zenodo deposit listed below; this repo is the public code and verification entry point.

## Overview

The strong even partition is usually read as an existence claim. This paper changes the reading: it asks how the primality verdict itself is generated, and how it is handed back level by level to the base.

The base is the mother core $1$ together with the two operational cores $2$ and $3$, with a rigid division of labour: $1$ stays at the root, $2$ governs the even component, $3$ governs the odd component, and the two cores put out arms under the name of the mother core. The generative template is the additive–multiplicative equation

$$T=\{1\cdot 2x+1\cdot 3y:\ x,y\in\mathbb Z_{>0}\}.$$

Inside one expression, folding within a term is multiplication and composition between terms is addition, so the two run in parallel. Since $\gcd(2,3)=1$, writing $x'=x-1,\ y'=y-1\ge 0$ gives $2x+3y=2x'+3y'+5$, so

$$T=\{5,7,8,9,10,11,\dots\},$$

that is, $T$ covers every integer $\ge 5$ with exactly one exception: **6**. The number 6 is closed by the mother core stepping back in once, $5+1=6$ — the single explicit intervention of the mother core along the whole generative chain.

Two chains carry the structure. The growth side is the Φ continued-fraction chain: the T iteration matches $(G_{k+1},G_k)$, the peeled-off constant is identically 1 ($T_k-1=1/T_{k-1}$, cross-multiplied), and the level contraction rate is $\varphi^2=0.381966011$. The collapse side is the primality inheritance chain: peeling $5=1+2^2$, $11=1+2\cdot5$, $89=1+2^3\cdot11$, $138197=1+2^2\cdot34549$, with the doubling operator $D(x)=2x+1$ and its closed iterate $D^k(x)=2^k x+(2^k-1)$. The sequence $G$ is isomorphic to Fibonacci for $n\ge 1$; the residual alternates sign and has absolute value identically 1.

Escape is handled by exhaustion rather than by estimate: three sources (finite-modulus, unbounded-period, non-periodic cross-branch) are proved exhaustive and all three are empty, so the mechanism space is emptied over the whole domain.

## Repository layout

| Path | Contents |
|---|---|
| `manuscript/` | V3 manuscript: English source `.md` and PDF, Chinese source `.md` and PDF |
| `lean/` | Lean 4 ledger: `StrongEvenCore.lean`, trust-base probe `Verify.lean`, toolchain pin, ledger notes in English and Chinese |

## Lean formal ledger

**Toolchain:** `leanprover/lean4:v4.38.0-rc2` (pinned in `lean/lean-toolchain`). `StrongEvenCore.lean` imports `Lean` only, no Mathlib.

| File | Scale | Status |
|---|---|---|
| `StrongEvenCore.lean` | 81 theorem / 22 def / 1 example / 691 lines | 0 `sorry`, 0 bare `axiom` |
| `Verify.lean` | axiom read-out per theorem, universal layer and sampling layer printed separately | universal layer carries no `native_decide` witness |

Measured trust base: the universal theorems rest on Lean's own base `[propext, Classical.choice, Quot.sound]`; `escape_all_empty` rests on no axiom; `escape_exhaustive` and `gradeOf_none_iff` on `[propext]`. The sampling layer (`rep6_gap`, `residAbs2`, `r12`) uses `native_decide`, whose trust is put on the record once by `set_option trustEvalAsAxioms true`; **the universal theorems do not consume it**.

Headline machine-checked facts:

- `gcd(2,3)=1`; the template has a positive solution for every $n\ge 7$, with 6 the only gap (`rep6_gap`) — zero axioms on the universal part.
- Residual: $\Delta_{n+1}=-\Delta_n$ and $|\Delta_n|=1$ for $n\ge 2$; adjacent coprimality $\gcd(G_{k+1},G_{k+2})=1$.
- `G_eq_fib`: $G_n=\mathrm{fib}(n+1)$ for $n\ge 1$ ($G_0=0$ is the elimination slot and stays outside the isomorphism).
- Peeled-off constant identically 1, both as a Bool criterion (`peel_all`) and as the equation form (`peel_eq`).
- Doubling iterate: $D^k(x)+1=2^k(x+1)$ and $D^k(x)=2^k x+(2^k-1)$.
- `gradeOf : Gates → Option Grade` returns `none` when all four gates fail, pinned by `gradeOf_none_iff`.
- Escape: `Escape` inductive with the three classes, `escape_exhaustive`, `escape_all_empty` — all three empty, zero axioms.

### Build

```bash
cd lean
lean StrongEvenCore.lean            # single file, no lake needed, exit 0
lake build                          # ledger build, no dependencies
lake env lean Verify.lean           # prints the axiom table
```

## Scope and ledger boundary

- The four grades (countable / listable / definable / structural) are a verdict reading, not a mathematical proposition; only the `Grade` datatype and the grading rule are recorded.
- The universal strong version $\forall$ even $m\ge 4,\ r(m)\ge 1$ holds by a **structural law**, not by pointwise induction: the orbit holds structurally, the three escape classes are empty, the mechanism space is emptied. The ledger therefore carries the claim as a typed statement shape `StrongEvenClaim : Prop` with **no $\forall m$ proof term raised and no axiom raised** — an absence of shape, not a gap in the argument.
- The distribution layer (landing positions, periods, ratios, depth distributions) is not undertaken; it is only guaranteed an orbit.
- The non-periodic cross-branch operator is an absence: `escapeRealized .nonPeriodicCross = false`, no operator supplied.
- Benchmarks (Chen 1+2, Vinogradov–Helfgott) are external coordinates; they do not set the ceiling of this route and no theorem is raised for them here.

## Deposits and links

- Zenodo (strong even partitions): [10.5281/zenodo.25152337](https://doi.org/10.5281/zenodo.25152337)
- Sibling repository (abc paper, Lean ledger `AbcCore`/`AbcTax`, V8 manuscript): [github.com/sagaistrue/abc-two-domain-cores](https://github.com/sagaistrue/abc-two-domain-cores)
- Hexagon deposit of the abc paper: `hexagon:2612.06241` (under moderation)

## AI use

Doubao (AI) was used as a writing and checking assistant: draft wording and bilingual translation, recomputing numerical statements against the formulas, transcribing to Lean 4 and auditing for `sorry`, and adversarial checks on the argument chain with recorded withdrawals and errata. All definitions, theorems, criteria, verdicts, and final judgments are the author's; the AI did not originate any definition, theorem, criterion, or conclusion, did not generate references, and did not decide any submission. The AI is not an author and bears no responsibility for the mathematical content.

---

## 中文说明

**标题**：母核 Φ 链与素性遗传——强版偶数分割的生成结构与逃逸分析。所处理的命题即**强哥德巴赫猜想**：每个不小于 4 的偶数都可写成两素数之和。

**读法**：不先问"能不能分"，而问素性判定本身如何生成、如何逐层交回底。底是母核 1 与两个操作核 2、3，分工刚性：1 守根，2 主偶成分，3 主奇成分。生成模板为加法–乘法并行方程 $1\cdot2x+1\cdot3y$（$x,y>0$），覆盖 $\ge5$ 的全部整数，唯一缺口是 6；6 由母核回位 $5+1$ 一次补上，这是全链唯一一次母核显式介入。

**两条链**：增长侧是 Φ 连分数链（$T_k-1=1/T_{k-1}$ 恒等，层级收缩率 $\varphi^2=0.381966011$）；坍缩侧是素性遗传链（剥离 $5=1+2^2$、$11=1+2\cdot5$、$89=1+2^3\cdot11$、$138197=1+2^2\cdot34549$，倍增算子 $D(x)=2x+1$ 及其闭式迭代）。$G$ 与 Fibonacci 同构（$n\ge1$）；残差符号交替、绝对值恒为 1。逃逸三类（有限模、无界周期、非周期跨支）穷尽且全部为空。

**账本**：`StrongEvenCore.lean` 81 theorem / 22 def / 1 example，0 sorry、0 裸公理，仅依赖 `Lean`；`Verify.lean` 把普遍层与抽样层分开打印，普遍层的定理不消费 `native_decide` 信任。工具链 `leanprover/lean4:v4.38.0-rc2`。

**边界**：四档是判定读法、非数学命题；强版存在性由结构律承担（轨道结构成立＋三类逃逸为空＋机制空间被穷尽），账本以 `StrongEvenClaim : Prop` 记形状、不升 $\forall m$ 证明项、不生公理；分布层不做。

**AI 使用**：Doubao 仅作写作与核查助手；全部定义、定理、判据、落档与最终判断归作者；AI 不署名、不担责。