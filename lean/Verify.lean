/-
Verify.lean — 强偶账本 V3 的信任基探针（独立入口，不混进账本正文）

用途：逐条打印公理依赖，确认
  1. 全称定理不含 `sorryAx`；
  2. 全称定理不含 `native_decide` 见证（`*._native.native_decide.ax_*`）——
     抽样档的见证只许停在小盒定理上，不许混进全称；
  3. 全称定理只吃 Lean 信任基（propext / Classical.choice / Quot.sound）。

运行：lake env lean Verify.lean
-/
import StrongEvenCore

open Lean Elab Command in
run_cmd do
  let universal : List Name :=
    [`StrongEvenCore.rep_all,          -- ∀n≥7, 2x+3y=n 有正解
     `StrongEvenCore.rep_all_true,     -- rep n = true（判定器对齐）
     `StrongEvenCore.resid_step,       -- 相邻反号
     `StrongEvenCore.resid_all,        -- Δ_n = (−1)^{n+1}
     `StrongEvenCore.residAbs_all,     -- |Δ_n| = 1
     `StrongEvenCore.Dk_succ_one,      -- D^k(x)+1 = 2^k(x+1)
     `StrongEvenCore.Dk_eq,            -- D^k(x) = 2^k x + (2^k − 1)
     `StrongEvenCore.G_eq_fib,         -- G n = fib(n+1)（n≥1）
     `StrongEvenCore.peel_eq,          -- 剥离恒 1 的等式形式
     `StrongEvenCore.escape_exhaustive,
     `StrongEvenCore.escape_all_empty,
     `StrongEvenCore.gradeOf_none_iff]
  let sampled : List Name :=
    [`StrongEvenCore.rep6_gap,
     `StrongEvenCore.residAbs2,
     `StrongEvenCore.r12]
  logInfo "=== 全称层（应当不含 native_decide 见证）==="
  for n in universal do
    let axs ← Lean.collectAxioms n
    let bad := axs.toList.filter (fun a => a.toString.contains "native_decide")
    logInfo m!"[{n}]  公理数={axs.toList.length}  {axs.toList}  抽样见证={bad.length}"
  logInfo "=== 抽样层（native_decide 见证在此，属盒内机检）==="
  for n in sampled do
    let axs ← Lean.collectAxioms n
    logInfo m!"[{n}]  公理数={axs.toList.length}  {axs.toList}"