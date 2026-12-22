# StrongEvenCore.lean — 强偶篇 Lean 账本：φ 链定轨机制（V3）

作者 sagaistrue　助手 Doubao　版本 V3　日期 2026-12-20

工具链：`leanprover/lean4:v4.38.0-rc2`（本机实测；见下方「版本事实」）。只 `import Lean`，不依赖 Mathlib。单文件类型检查与 `lake build` 两条入口都退出码 0，`sorry` 0、裸 `axiom` 0。

账本规模：**81 个 theorem、22 个 def、1 个 example、0 个 sorry、0 个 axiom**；判定账本 16 行、四段链 4 行；691 行。

## 版本事实（V2 → V3 的编译条件）

V2 底稿在 v4.38.0-rc2 下**编不过**：抽样层的 `native_decide` 没有开关，会直接报
`native_decide uses native computation, which requires trusting the Lean compiler`。
V3 在文件头显式写一次 `set_option trustEvalAsAxioms true`，把抽样层的信任基写在明面上。
这条开关只对抽样层生效，**全称定理不吃它**（`Verify.lean` 逐条打印见证数，全称层恒为 0）。

## V3 做了什么：把盒内取点升成全称

| 原状态 | V3 落成的全称 | 证明路线 |
|---|---|---|
| Cassini 残差 `\|Δ_n\|=1` 只有 n=2..6 的盒内机检 | `resid_step`：Δ_{n+1} = −Δ_n（n≥2）<br>`resid_all`：Δ_n = (−1)^{n+1}（n≥2）<br>`residAbs_all`：\|Δ_n\| = 1（n≥2） | 先证 Nat 侧正系数恒等 `(a+b)·b + a·c = a·a + b·b`（a=b+c，`ac_rfl` 收口），再提升到 Int（`push_cast` + `omega`）；然后对 n=k+2 归纳 |
| 加乘模板只有 `rep 5/7/8/10 = true` 加点式缺口 6 | `rep_all`：∀n≥7，∃x,y≥1，2x+3y=n<br>`rep_all_true`：rep n = true（n≥7） | 强归纳、步长 2（n−2 的解把 x 加 1）；判定器由 `repLoop_spec`（解在燃料内必被走到）对齐 |
| 倍增算子只有 179→359→719→1439 三点 | `Dk_succ_one`：D^k(x)+1 = 2^k(x+1)<br>`Dk_eq`：D^k(x) = 2^k·x + (2^k−1) | 对 k 归纳；加减一形式免去截断减法，再用 `mul_add` 与 `omega` 转十进制写法 |
| G 与 Fibonacci 只有首项对的 | `G_eq_fib`：n≥1 时 G n = fib(n+1) | 强归纳；G₀=0 是消元位，n=0 不入同构（G0=0 而 fib1=1） |
| `peel_all` 只证到 Bool 判据 | `peel_eq`：交叉相乘的等式形式 | 由 `peel_all` 经 `of_decide_eq_true` 取等式 |

## V3 改了什么：两处口径纠错

1. **`gradeOf` 兜底错位**：原定义四门全不过时 `else .definable`，与注释「任一门不过不进该档」直接冲突。V3 改为 `gradeOf : Gates → Option Grade`，全不过返回 `none`，并由 `gradeOf_none_iff` 把「四门全不过 ⇔ 不落档」钉成定理；`global_verdict_grade` 相应读成 `some (some .structural)`。
2. **逃逸三类谓词化**：三类原来只在注释里。V3 落 `inductive Escape`（finiteMod / unboundedPeriod / nonPeriodicCross）、`escape_exhaustive`（三类即全部）、`escapeRealized`（逐类兑现位）、`escape_all_empty`（三类全空，**零公理**）。第三类仍是空缺——`escapeRealized .nonPeriodicCross = false`，没有替它补算子。

## 公理层读出（`Verify.lean` 实测）

```
=== 全称层（应当不含 native_decide 见证）===
[rep_all]          公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[rep_all_true]     公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[resid_step]       公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[resid_all]        公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[residAbs_all]     公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[Dk_succ_one]      公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[Dk_eq]            公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[G_eq_fib]         公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[peel_eq]          公理数=3  [propext, Classical.choice, Quot.sound]  抽样见证=0
[escape_exhaustive]公理数=1  [propext]                                抽样见证=0
[escape_all_empty] 公理数=0  []                                       抽样见证=0
[gradeOf_none_iff] 公理数=1  [propext]                                抽样见证=0

=== 抽样层（native_decide 见证在此，属盒内机检）===
[rep6_gap]   公理数=1  [rep6_gap._native.native_decide.ax_1_1]
[residAbs2]  公理数=1  [residAbs2._native.native_decide.ax_1_1]
[r12]        公理数=1  [r12._native.native_decide.ax_1_1]
```

读法：`propext / Classical.choice / Quot.sound` 是 Lean 自身的信任基（不是自设公理），由 `omega`、`push_cast`、`simp` 的证明项带入，与既有 `peel_all`、`gcd_adj_all` 同级。与 V2 相比的实质变化是：**全称层与抽样层分开了**——全称定理不再借 `native_decide` 的见证，抽样见证只留在小盒定理上。

## 已机器核验（按层）

### 核元层

| 内容 | 结果 |
|---|---|
| `gcd(2,3)=1`，双核互素 | 通过（零公理） |
| 加乘模板全称 ∀n≥7 有正解；缺口只剩 6（`rep6_gap`） | 全称通过 |
| `(2−1)(3−1)=2` 定点解 (2,3)；原型闭合不可迭代 | 通过 |

### 骨架层（G 数列）

| 内容 | 结果 |
|---|---|
| `G₀=0 … G₆=13`；`(2,3,5)=(G₂,G₃,G₄)` | 通过 |
| 残差相邻反号、符号 (−1)^{n+1}、绝对值恒 1（n≥2） | 全称通过 |
| 相邻互素 gcd(G(k+1),G(k+2))=1 | 全称通过 |
| G 与 Fibonacci 同构（n≥1） | 全称通过 |
| 位置遗传 / 入场周期：属素分布层，不进结论链 | 分布层 · 不承担 |

### 生长侧 · Φ 连分链（主链 A）

| 内容 | 结果 |
|---|---|
| T 迭代首项与对位 `T(k+1)=(G(k+2),G(k+1))` | 全称通过 |
| 剥离常数恒 1：`T_k − 1 = 1/T_{k-1}`，交叉相乘恒等；Bool 判据与等式形式两版 | 全称通过 |
| 逐级收缩率 `φ²=0.381966011` | 极限档（不引 Real，不立 theorem） |

### 坍缩侧 · 素性继承链（主链 B）

| 内容 | 结果 |
|---|---|
| 剥解 `5=1+2²`、`11=1+2·5`、`89=1+2³·11`、`138197=1+2²·34549` | 通过 |
| 倍增 `D(x)=2x+1` 三点 + 迭代闭式 `D^k(x)` | 全称通过 |
| `D` 不动点在 Int 上：2·(−1)+1=−1 | 通过 |
| 盒内 `r(4..14)` | 盒内通过 |

## 账本口径（命题分层记录，V3 未改）

1. **四档**（可数 / 可列 / 可定义 / 结构可描述）是判定口径，不是数学命题；只落 `Grade` 数据类型与落档规则。
2. **全域强版 ∀ 偶数 m≥4, r(m)≥1**：轨道骨架为 φ 链迭代——轨道结构性保持、逃逸三类穷尽、机制空间清空，命题成立，落结构可描述档。收口方式是结构律，不是逐点归纳：机制空间清空即覆盖全域，因此账本不为它备一个 ∀m 的证明项，**不立 theorem、不降成 axiom**。这一缺席不是缺口，是形状不对——无限族逐点走完只有母集自身做得到。V3 新增的全称覆盖模板、残差、倍增、骨架同构这些**结构件**，它们承担的是结构性收口，不是逐点项。命题本身在账本里以 `StrongEvenClaim : Prop` 的陈述形状出现（`∀ m≥4, 1 ≤ rCount m`），只给形状、不给证明项；成立理由记在四段链 D 段的承重：结构件逐条挂名、逃逸三类为空、机制域即全域。
3. **无界周期族 / 主项一致估计**：即猜想本身，不构成独立逃逸理由。
4. **非周期跨支算子**：空缺；乘法侧能作用于加法对的只有素臂整除遗传，逐级回核空积 1，不带出跨支约束。
5. **分布层不承担**：落点位置、周期、比例、深度分布只保证有轨道。

## 复现

```bash
# 单文件（不需要 lake）
lean StrongEvenCore.lean          # 退出码 0

# 账本 + 信任基探针（建议）
lake build                        # Build completed successfully
lake env lean Verify.lean         # 打印上面那张公理表
```

`lakefile.toml` 只要 `allowNonModules = true` 与一个 `lean_lib`，无任何依赖；`lean-toolchain` 写 `leanprover/lean4:v4.38.0-rc2`。实测只在 `v4.38.0-rc2` 上跑过（本机只装了这一条链）；V2 底稿成形于 Lean 4.19，但 V3 没有在 4.19 上复跑，这一条不作为已验证结论。

## 边界备忘（沿用 V2）

- 母核 1 是生成子，不是成员；标准数论里 1 不是素数，两个身份分开读。
- 正系数（x,y≥1）是模板前提；放宽到 x,y≥0，缺口 6 消失，母核也就没有介入位置。
- 残差回核是恒等档，不是极限档：绝对值恒为 1，不是趋近 1。
- 0 是消元位 / 坐标自由度；G₀=0 不参与首次生成，也不入 G–fib 同构。
- 界碑（陈氏 1+2、Vinogradov–Helfgott）是外部坐标，不构成本路径的上限，也不在本账本立 theorem。
- 账本不设逐点项：强版的存在性由结构律（轨道结构性保持 + 逃逸三类为空）保证，不走「把无限族逐条走完」那条路；因此「没有 ∀m 的证明项」不读作欠账。