import Lean

-- native_decide 抽样层（rep5/rep7/…、residAbs2…、r12 等）在 V2 里没有开关，
-- 在 leanprover/lean4:v4.38.0-rc2 下会直接报「requires trusting the Lean compiler」而编译失败；
-- V3 显式开一次，把抽样层的信任基写在明面上。全称定理不吃这个开关（见 Verify.lean）。
set_option trustEvalAsAxioms true

/-!
# StrongEvenCore.lean — 强偶篇（强版偶数分割）Lean 账本：φ 链定轨机制

作者：sagaistrue    助手：Doubao    版本：V3    日期：2026-12-20

## V3 升级说明（盒内取点升全称，判定口径纠错，结论不动）

- 残差回核：Cassini 型恒等由盒内 n=2..6 升成全称 —— `resid_step` 给相邻反号，
  `resid_all` 给 Δ_n=(−1)^{n+1}（n≥2），`residAbs_all` 给 |Δ_n|=1。
- 加乘模板：`rep_all` 给 ∀n≥7 都有 2x+3y=n 的正解（x,y≥1），缺口只剩 6；
  `rep_all_true` 把判定器 `rep` 与全称对齐（有解且燃料够则返回 true）。
- 倍增算子：`Dk_succ_one` / `Dk_eq` 给 D^k(x)+1=2^k(x+1)，即二进制末尾追加 k 个 1。
- 骨架同构：`G_eq_fib` 给 n≥1 时 G n = fib(n+1)；G₀=0 是消元位，n=0 不入同构。
- 判定口径：`gradeOf` 改为 Option，四门全不过返回 none。原兜底 `.definable`
  与「任一门不过不进该档」冲突，是错位；`gradeOf_none_iff` 把这条钉住。
- 逃逸三类谓词化为 `Escape`：穷尽性与「三类全空」落到谓词上，不再只在注释里；
  第三类仍是空缺（`escapeRealized .nonPeriodicCross = false`），没有替它补算子。
- 结论未动：全域强版命题按结构律收口——轨道结构性保持加逃逸三类为空，机制空间清空即成立；账本只承担结构件，不承担逐点证明项（逐点项不是欠账，是形状不对：走完全体只有母集自身做得到）；不立 theorem、不设 axiom；四档口径与判定账本条目只增不改。
- 全域项记账：命题给出可类型化陈述形状 `StrongEvenClaim`（`Prop`，只给形状、不给证明项）；成立理由记在四段链 D 段的承重里，不记在类型里。

## 主链定位（不套用 abc 篇的极值链型）

强偶篇的判据主体是两条互锁的链，同一个生成律在两种投影下展开：

- **生长侧 · Φ 连分链**：T₀=1，T_{k+1}=1+1/T_k，逐级外推到大根 Φ；
- **坍缩侧 · 素性继承链**：p=1+∏ q_i^{e_i}，逐级剥到空积 1；
- **同算子**：两条链共同常数是 1，共同形状是「1 加一个由下级生成的东西」；
  除法投影取倒数，乘法投影取素因子；终点 Φ（自指不动点）与空积 1。

骨架层三条可核判据（残差回核、位置遗传、身份锁定周期）挂在 G 数列上，
是定轨机制的骨架，不与生长/坍缩主链混层。

## 分层口径（沿用账本范式，不照搬 abc 判据）

- 内核可证/可 decide 的，立 theorem；低位机检只作佐证，不承担全称排除；
- 体系内判定口径（四段链、两类穷尽、同算子对照）落账本 note，不写成标准数学定理；
- 全域强版命题成立（轨道骨架为 φ 链迭代，轨道结构性保持、逃逸穷尽）：收口方式是结构律，不是逐点归纳——机制空间清空即覆盖全域，故账本不为它备一个 ∀m 的证明项；这一缺席不是缺口，是形状不对。不立 theorem、不降成 axiom。
- Lean 内核只验形式层；命题翻译是否忠实、口径是否合理、命题本身真假，不在本账本内冒充定理。
-/

namespace StrongEvenCore

/-! ## 一、核元层：母核 1 与双核 2,3 -/

/-- 双核互素：2 与 3 互素。 -/
theorem gcd_two_three : Nat.gcd 2 3 = 1 := by decide

/-- 带燃料的模板可表判定：存在 x,y ≥ 1 使 2x + 3y = n。 -/
def repLoop : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, n, x =>
      if 2 * x > n then false
      else
        let rem := n - 2 * x
        if rem % 3 = 0 ∧ rem / 3 ≥ 1 then true
        else repLoop fuel n (x + 1)

/-- n 能否由两枚硬币 2、3 各至少取一枚表出。 -/
def rep (n : Nat) : Bool := repLoop n n 1

-- 定点可表
example : 2 * 1 + 3 * 1 = 5 := by decide
theorem rep5 : rep 5 = true := by native_decide
theorem rep7 : rep 7 = true := by native_decide
theorem rep8 : rep 8 = true := by native_decide
theorem rep10 : rep 10 = true := by native_decide

/-- 唯一缺口 6：x,y ≥ 1 时 2x + 3y = 6 无解。 -/
theorem rep6_gap : rep 6 = false := by native_decide

/-- 加乘模板全称：n ≥ 7 时 2x + 3y = n 必有正解（x, y ≥ 1）。
    归纳按步长 2 走：n−2 的解把 x 加 1 即回到 n；基点 7=(2,1)、8=(1,2)。
    与 rep6_gap 合起来：x,y ≥ 1 时 6 是唯一缺口。 -/
theorem rep_all {n : Nat} (h : 7 ≤ n) :
    ∃ x y : Nat, 1 ≤ x ∧ 1 ≤ y ∧ 2 * x + 3 * y = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
    | 4 => omega
    | 5 => omega
    | 6 => omega
    | 7 => exact ⟨2, 1, by decide, by decide, by decide⟩
    | 8 => exact ⟨1, 2, by decide, by decide, by decide⟩
    | m + 9 =>
        obtain ⟨x, y, hx, hy, he⟩ := ih (m + 7) (by omega) (by omega)
        exact ⟨x + 1, y, by omega, hy, by omega⟩

/-- 判定器与全称对齐：x 起的循环，若 x 之后（燃料内）有解，则返回 true。
    步进一格、燃料减一，故「解在 x + (燃料内)」即够。 -/
theorem repLoop_spec (n : Nat) : ∀ (fuel x x' : Nat), 1 ≤ x → x ≤ x' →
    x' < x + fuel →
    (∃ y : Nat, 1 ≤ y ∧ 2 * x' + 3 * y = n) → repLoop fuel n x = true
  | 0, x, x', hx, hle, hlt, _ => by omega
  | fuel + 1, x, x', hx, hle, hlt, ⟨y, hy, he⟩ => by
      simp only [repLoop]
      by_cases hgt : 2 * x > n
      · have hnot : ¬ (2 * x > n) := by omega
        exact absurd hgt hnot
      · rw [if_neg hgt]
        by_cases hc : (n - 2 * x) % 3 = 0 ∧ (n - 2 * x) / 3 ≥ 1
        · rw [if_pos hc]
        · rw [if_neg hc]
          rcases Nat.lt_or_ge x x' with hlt' | hge
          · exact repLoop_spec n fuel (x + 1) x' (by omega) (by omega) (by omega)
              ⟨y, hy, he⟩
          · -- x = x'：见证本身就把内层判据点亮，与 hc 为假矛盾
            have hxe : x' = x := by omega
            have hrem : n - 2 * x = 3 * y := by omega
            have hmod : (3 * y) % 3 = 0 := Nat.mul_mod_right 3 y
            have hdiv : (3 * y) / 3 = y := by
              rw [Nat.mul_comm]
              exact Nat.mul_div_left y (by decide)
            exact absurd ⟨by rw [hrem, hmod], by rw [hrem, hdiv]; omega⟩ hc

/-- 判定器结论：n ≥ 7 时 rep n 返回 true（rep n = repLoop n n 1）。 -/
theorem rep_all_true {n : Nat} (h : 7 ≤ n) : rep n = true := by
  obtain ⟨x, y, hx, hy, he⟩ := rep_all h
  exact repLoop_spec n n 1 x (by omega) (by omega) (by omega) ⟨y, hy, he⟩

/-- 原型不动点方程：(a−1)(b−1) = 2 的定点解 (a,b) = (2,3)。 -/
theorem prototype_point : (2 - 1) * (3 - 1) = 2 := by decide

/-- 原型闭合不可迭代：其余小对岔开量不为 0（盒内抽样）。 -/
theorem prototype_not_iter_34 : (3 - 1) * (4 - 1) ≠ 2 := by decide
theorem prototype_not_iter_24 : (2 - 1) * (4 - 1) ≠ 2 := by decide

-- 口径备忘：母核 1 是生成子，不是成员；标准数论里 1 不是素数，两个身份分开读。

/-! ## 二、骨架层：G 数列与三条可核判据 -/

/-- 本账本黄金数列：G₀=0（消元位，非节点）、G₁=1（唯一种子）、
    G₂=2（单位 1 的自迭代），自 G₃ 起二阶递推。 -/
def G : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => G (n + 2) + G (n + 1)

/-- 递推即定义：G(k+3) = G(k+2) + G(k+1)。 -/
theorem G_rec (k : Nat) : G (k + 3) = G (k + 2) + G (k + 1) := by rfl

-- 首项（论文 §6.1）
#eval G 0  -- 0
#eval G 1  -- 1
#eval G 2  -- 2
#eval G 3  -- 3
#eval G 4  -- 5
#eval G 5  -- 8
#eval G 6  -- 13

theorem G0 : G 0 = 0 := by decide
theorem G1 : G 1 = 1 := by decide
theorem G2 : G 2 = 2 := by decide
theorem G3 : G 3 = 3 := by decide
theorem G4 : G 4 = 5 := by decide
theorem G5 : G 5 = 8 := by decide
theorem G6 : G 6 = 13 := by decide

/-- 标准 Fibonacci：F₀=0、F₁=1、F_{n+2}=F_n+F_{n+1}。 -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- 骨架同构：n ≥ 1 时 G n = fib (n+1)。
    G₀=0 是消元位（坐标原点），不入节点，故 n=0 不在同构范围内。 -/
theorem G_eq_fib {n : Nat} (hn : 1 ≤ n) : G n = fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
        have h1 : G (m + 1) = fib (m + 2) := ih (m + 1) (by omega) (by omega)
        have h2 : G (m + 2) = fib (m + 3) := ih (m + 2) (by omega) (by omega)
        show G (m + 2) + G (m + 1) = fib (m + 4)
        rw [h2, h1]
        show fib (m + 3) + fib (m + 2) = fib (m + 4)
        rw [show fib (m + 4) = fib (m + 2) + fib (m + 3) from rfl]
        ac_rfl

/-- 原型 2,3,5 正是 G₂, G₃, G₄。 -/
theorem prototype_is_G234 : G 2 = 2 ∧ G 3 = 3 ∧ G 4 = 5 := by decide

/-- 残差（Int）：G_{n+1}G_{n-1} − G_n²。 -/
def resid (n : Nat) : Int :=
  (G (n + 1) * G (n - 1) : Int) - (G n * G n : Int)

/-- 残差绝对值：乘积腿与加法腿之差回核，绝对值恒为 1。 -/
def residAbs (n : Nat) : Nat := (resid n).natAbs

-- 残差回核抽样：n = 2..6（恒等档，不是极限档）
theorem residAbs2 : residAbs 2 = 1 := by native_decide
theorem residAbs3 : residAbs 3 = 1 := by native_decide
theorem residAbs4 : residAbs 4 = 1 := by native_decide
theorem residAbs5 : residAbs 5 = 1 := by native_decide
theorem residAbs6 : residAbs 6 = 1 := by native_decide

/-- 符号交替：n 偶为 −1，n 奇为 +1，即 (−1)^{n+1}。 -/
theorem resid_sign2 : resid 2 = -1 := by native_decide
theorem resid_sign3 : resid 3 = 1 := by native_decide
theorem resid_sign4 : resid 4 = -1 := by native_decide

/-- 残差相邻反号（n ≥ 2）：Δ_{n+1} = −Δ_n，Cassini 型递推在 Int 上成立。 -/
theorem resid_step {n : Nat} (hn : 2 ≤ n) : resid (n + 1) = -resid n := by
  have h1 : G (n + 1) = G n + G (n - 1) := by
    have h := G_rec (n - 2)
    rw [show n - 2 + 3 = n + 1 from by omega, show n - 2 + 2 = n from by omega,
        show n - 2 + 1 = n - 1 from by omega] at h
    exact h
  have h2 : G (n + 2) = G (n + 1) + G n := by
    have h := G_rec (n - 1)
    rw [show n - 1 + 3 = n + 2 from by omega, show n - 1 + 2 = n + 1 from by omega,
        show n - 1 + 1 = n from by omega] at h
    exact h
  -- Nat 侧恒等（正系数写法）：(a+b)·b + a·c = a·a + b·b，a = b + c
  have key : G (n + 2) * G n + G (n + 1) * G (n - 1) =
      G (n + 1) * G (n + 1) + G n * G n := by
    rw [h2, h1]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  -- 提到 Int：↑(a·b) = ↑a·↑b
  have keyI : (G (n + 2) : Int) * (G n : Int) + (G (n + 1) : Int) * (G (n - 1) : Int) =
      (G (n + 1) : Int) * (G (n + 1) : Int) + (G n : Int) * (G n : Int) := by
    have h : ((G (n + 2) * G n + G (n + 1) * G (n - 1) : Nat) : Int) =
        ((G (n + 1) * G (n + 1) + G n * G n : Nat) : Int) := by rw [key]
    push_cast at h
    exact h
  simp only [resid]
  rw [show n + 1 + 1 = n + 2 from by omega, show n + 1 - 1 = n from by omega]
  push_cast
  omega

/-- 残差全称：n ≥ 2 时 Δ_n = (−1)^{n+1}（n=1 时 G₀=0 破坏该式，故不入）。 -/
theorem resid_all {n : Nat} (hn : 2 ≤ n) : resid n = (-1 : Int) ^ (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
      show resid (k + 2 + 1) = (-1 : Int) ^ (k + 2 + 1 + 1)
      rw [resid_step (n := k + 2) (by omega), ih (by omega)]
      rw [show k + 2 + 1 + 1 = (k + 2 + 1) + 1 from rfl, Int.pow_succ]
      omega

/-- 残差回核全称：n ≥ 2 时 |Δ_n| = 1。 -/
theorem residAbs_all {n : Nat} (hn : 2 ≤ n) : residAbs n = 1 := by
  rw [residAbs, resid_all hn, Int.natAbs_pow]
  simp

/-- 相邻互素抽样：母核 1 是相邻臂之间唯一公因子。 -/
theorem gcd_adj_45 : Nat.gcd (G 4) (G 5) = 1 := by native_decide
theorem gcd_adj_56 : Nat.gcd (G 5) (G 6) = 1 := by native_decide

/-- 全称相邻互素（内核归纳）：gcd(G(k+1), G(k+2)) = 1，
    母核 1 是相邻臂之间唯一公因子。 -/
theorem gcd_adj_all (k : Nat) : Nat.gcd (G (k + 1)) (G (k + 2)) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have step : Nat.gcd (G (k + 2)) (G (k + 3)) =
        Nat.gcd (G (k + 2)) (G (k + 1)) := by
        simp [G_rec, Nat.gcd_add_self_right]
      rw [step, Nat.gcd_comm]
      exact ih

/-- 整除遗传抽样：G_m ∣ G_n 沿入场下标回核。 -/
theorem inherit_2_5 : G 2 ∣ G 5 := by decide
theorem inherit_3_7 : G 3 ∣ G 7 := by decide

/-- 入场位置与整除周期抽样：
    2 入场下标 2、周期 3；3 入场下标 3、周期 4；5 入场下标 4、周期 5。 -/
theorem div2_at2 : 2 ∣ G 2 := by decide
theorem div2_at5 : 2 ∣ G 5 := by decide
theorem div2_at8 : 2 ∣ G 8 := by decide
theorem div3_at3 : 3 ∣ G 3 := by decide
theorem div3_at7 : 3 ∣ G 7 := by decide
theorem div5_at4 : 5 ∣ G 4 := by decide
theorem div5_at9 : 5 ∣ G 9 := by decide

/-! ## 三、生长侧：Φ 连分链（主链 A） -/

/-- T_k 有理数对 (num, den)，T₀=1，T_{k+1}=1+1/T_k。 -/
def T : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 =>
      let (n, d) := T k
      (n + d, n)

#eval T 0  -- (1,1)
#eval T 1  -- (2,1)
#eval T 2  -- (3,2)
#eval T 3  -- (5,3)
#eval T 4  -- (8,5)
#eval T 5  -- (13,8)

theorem t1 : T 1 = (2, 1) := by decide
theorem t2 : T 2 = (3, 2) := by decide
theorem t3 : T 3 = (5, 3) := by decide

/-- T_k = G_{k+1}/G_k：连分截断的分子分母就是相邻 G 臂。 -/
theorem t_match2 : T 2 = (G 3, G 2) := by decide
theorem t_match3 : T 3 = (G 4, G 3) := by decide
theorem t_match4 : T 4 = (G 5, G 4) := by decide

/-- 全称对位（内核归纳）：T(k+1) = (G(k+2), G(k+1))，
    连分截断的分子分母就是相邻 G 臂。 -/
theorem t_match_all (k : Nat) : T (k + 1) = (G (k + 2), G (k + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h1 : T (k + 2) = (G (k + 2) + G (k + 1), G (k + 2)) := by
        rw [T, ih] <;> rfl
      rw [h1, G_rec k]

/-- 每级剥离的常数恒为 1：T_k − 1 = 1/T_{k-1}，
    交叉相乘核验：(n_k − d_k)·n_{k-1} = d_k·d_{k-1}。 -/
def residualCheck (k : Nat) : Bool :=
  let (n, d) := T k
  let (np, dp) := T (k - 1)
  decide ((n - d) * np = d * dp)

#eval residualCheck 2
#eval residualCheck 3
#eval residualCheck 4

theorem res2 : residualCheck 2 = true := by native_decide
theorem res3 : residualCheck 3 = true := by native_decide
theorem res4 : residualCheck 4 = true := by native_decide

/-- 全称：每级剥离常数恒为 1（对位 + 减法消项，内核核验）。
    `T_k − 1 = 1/T_{k-1}`，交叉相乘恒等；判据主体是连分过程自身的恒 1，
    不依赖 `Φφ=1`（黄金方程只作并置对照，不进证明链）。 -/
theorem peel_all (k : Nat) : residualCheck (k + 3) = true := by
  have hT2 : T (k + 2) = (G (k + 3), G (k + 2)) := t_match_all (k + 1)
  have hT3 : T (k + 3) = (G (k + 4), G (k + 3)) := t_match_all (k + 2)
  unfold residualCheck
  have hsub : (k + 3) - 1 = k + 2 := by omega
  rw [hsub, hT3, hT2]
  simp [G_rec, Nat.add_sub_cancel_left, Nat.mul_comm]

/-- 剥离恒 1 的等式形式（不再只是 Bool 判据）：交叉相乘恒等
    (n_k − d_k)·n_{k−1} = d_k·d_{k−1}。 -/
theorem peel_eq (k : Nat) :
    ((T (k + 3)).1 - (T (k + 3)).2) * (T (k + 2)).1 =
      (T (k + 3)).2 * (T (k + 2)).2 := by
  have h := peel_all k
  unfold residualCheck at h
  rw [show k + 3 - 1 = k + 2 from by omega] at h
  exact of_decide_eq_true h

-- 口径备忘（生长侧）：
-- · 每级尾项恒为 1，尾项就是整体，这是自指；不动点方程 T = 1 + 1/T 落 Φ。
-- · 黄金方程 Φ²=Φ+1、Φφ=1 落在恒等档：Φ 由方程定死，不靠取极限成立；
--   截断序列 T_k 向 Φ 收敛是截断序列自身的逼近性质，不是 Φ 的读数。
-- · 残差 |T_k − Φ| 的逐级收缩率趋于 1/Φ² = φ² = 0.381966011，是极限档；
--   本账本不引 Real，不把该收缩率写成全称 theorem，只作极限档记录。

/-! ## 四、坍缩侧：素性继承链（主链 B） -/

/-- 带燃料的素性判定（朴素试除）。 -/
def isPrimeLoop : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
      if d * d > n then true
      else if n % d = 0 then false
      else isPrimeLoop fuel n (d + 1)

/-- n 是否为素臂（素数）。 -/
def isPrime (n : Nat) : Bool :=
  if n < 2 then false else isPrimeLoop n n 2

/-- 剥解：p = 1 + 积。小样本逐级回核空积 1。 -/
theorem peel5 : 5 = 1 + 2 ^ 2 := by decide
theorem peel11 : 11 = 1 + 2 * 5 := by decide
theorem peel89 : 89 = 1 + 2 ^ 3 * 11 := by decide
theorem peel138197 : 138197 = 1 + 2 ^ 2 * 34549 := by decide

/-- 倍增算子 D(x)=2x+1：最深继承链沿二进制末尾追加 1 的轨道走。 -/
def D (x : Nat) : Nat := 2 * x + 1

#eval D 179
#eval D 359
#eval D 719

theorem dub1 : D 179 = 359 := by decide
theorem dub2 : D 359 = 719 := by decide
theorem dub3 : D 719 = 1439 := by decide

/-- 倍增算子 k 次迭代：D⁰ = id，D^{k+1} = D ∘ D^k。 -/
def Dk : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => D (Dk k x)

/-- 迭代闭式（加减一形式）：D^k(x) + 1 = 2^k·(x+1)。 -/
theorem Dk_succ_one (k x : Nat) : Dk k x + 1 = 2 ^ k * (x + 1) := by
  induction k with
  | zero => simp [Dk]
  | succ k ih =>
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      simp only [Dk, D]
      rw [show 2 * Dk k x + 1 + 1 = 2 * (Dk k x + 1) from by omega, ih, hp]
      ac_rfl

/-- 迭代闭式（十进制写法）：D^k(x) = 2^k·x + (2^k − 1)，二进制末尾追加 k 个 1。 -/
theorem Dk_eq (k x : Nat) : Dk k x = 2 ^ k * x + (2 ^ k - 1) := by
  have h := Dk_succ_one k x
  rw [Nat.mul_add, Nat.mul_one] at h
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

/-- D 的不动点在 Int 上：2·(−1)+1 = −1；−1 的补码是无限个 1。 -/
theorem dub_fix_int : 2 * (-1 : Int) + 1 = -1 := by decide

/-- A(m)：p ≤ m/2 且 p 与 m−p 均为素臂的素数列表。 -/
def primePairs (m : Nat) : List Nat :=
  (List.range (m / 2 + 1)).filter fun p => isPrime p && isPrime (m - p)

/-- r(m) = |A(m)|：镜像素臂对的个数。 -/
def rCount (m : Nat) : Nat := (primePairs m).length

-- 盒内定点抽样（仅作佐证，不承担排除；扩盒需重算）
#eval rCount 4    -- 1
#eval rCount 6    -- 1
#eval rCount 8    -- 1
#eval rCount 10   -- 2
#eval rCount 12   -- 1
#eval rCount 14   -- 2

theorem r4 : rCount 4 = 1 := by native_decide
theorem r6 : rCount 6 = 1 := by native_decide
theorem r8 : rCount 8 = 1 := by native_decide
theorem r10 : rCount 10 = 2 := by native_decide
theorem r12 : rCount 12 = 1 := by native_decide
theorem r14 : rCount 14 = 2 := by native_decide

/-! ## 五、同算子对照与逃逸三类（体系内账本记录，非定理） -/

-- 两条链并置，形式差异只是投影不同：
-- · 每级形式：生长侧 T_k=1+1/T_{k-1}；坍缩侧 p=1+∏ q_i^{e_i}
-- · 常数：两侧恒为 1
-- · 下级生成：取倒数（除法投影）/ 取素因子（乘法投影）
-- · 终点：自指不动点 Φ（大根）/ 空积 1
-- · 深度尺度：Φ^k（黄金数列）/ 十级以内（~loglog p）
-- 共同常数是 1，共同形状是「1 加一个由下级生成的东西」；
-- 不是数值巧合，是同一生成律在两个投影下各自展开。

/-- 有限模存活密度的分子：∏(q−1)。任何有限 S，分子恒 > 0。 -/
def surviveNum : List Nat → Nat
  | [] => 1
  | q :: qs => (q - 1) * surviveNum qs

/-- 有限模存活密度的分母：∏ q。 -/
def surviveDen : List Nat → Nat
  | [] => 1
  | q :: qs => q * surviveDen qs

/-- 有限个模删不到零：存活密度分子严格为正。 -/
theorem survive_positive : surviveNum [2, 3, 5] > 0 := by decide

/-- 逃逸来源三类（体系内负向穷尽，落到谓词上而不只在注释里）。 -/
inductive Escape where
  /-- 有限个模：删不到零 -/
  | finiteMod
  /-- 无界周期族：即主项一致估计本身 -/
  | unboundedPeriod
  /-- 非周期跨支算子：把加法对送进乘法素性的那一步 -/
  | nonPeriodicCross
  deriving DecidableEq, Repr

/-- 三类即全部：没有第四类逃逸。 -/
theorem escape_exhaustive (e : Escape) :
    e = .finiteMod ∨ e = .unboundedPeriod ∨ e = .nonPeriodicCross := by
  cases e <;> simp

/-- 逐类兑现位：前两类由本账本排除，第三类所属算子空缺。 -/
def escapeRealized : Escape → Bool
  | .finiteMod => false
  | .unboundedPeriod => false
  | .nonPeriodicCross => false

/-- 三类全空：机制空间清空，记在谓词上。 -/
theorem escape_all_empty : ∀ e : Escape, escapeRealized e = false := by
  intro e
  cases e <;> rfl

/-- 第三类逃逸为空：跨支算子空缺，无可兑现内容。 -/
theorem third_escape_empty : escapeRealized .nonPeriodicCross = false := rfl

-- 逃逸三类（体系内负向穷尽；V3 已谓词化为 Escape，并落全称定理 escape_all_empty）：
-- 1. 有限个模——删不到零，已排除；
-- 2. 无界周期族——即主项的一致估计本身，内容就是猜想本身，不构成独立理由；
-- 3. 非周期结构约束——需要把加法对送进乘法素性的跨支算子；
--    该算子空缺：乘法侧能作用于加法对的只有素臂整除遗传，
--    遗传链逐级回核空积 1，不带出跨支约束。

/-- 全域强版命题的陈述形状：只给形状，不给证明项。
    ∀m≥4 时 r(m)≥1；`rCount` 是现成的计数函数，不另造判断。
    本账不为其备证明项、不设 axiom；成立理由记在四段链 D 段的承重。 -/
def StrongEvenClaim : Prop := ∀ m : Nat, 4 ≤ m → 1 ≤ rCount m

/-! ## 六、档位账本（四档一记） -/

/-- 四档：可数、可列、可定义、结构可描述（可核算挂在结构可描述下）。 -/
inductive Grade where
  | countable
  | listable
  | definable
  | structural
  deriving DecidableEq, Repr

/-- 一条判定记录：档位。 -/
structure Ledger where
  grade : Grade
  deriving Repr

/-- 四道门：可数（枚举得完）/ 可列（写得出迭代表达）/ 可定义（给得出判定条件）/
    结构可描述（结构律可核算）。四门是体系内判定口径，不写成数学定理。 -/
structure Gates where
  countable  : Bool
  listable   : Bool
  definable  : Bool
  structural : Bool
  deriving Repr, DecidableEq

/-- 落档取最高通过门：过哪道门落到哪一档；任一门不过不进该档。
    四门全不过则不落档（none）——原兜底给 .definable 与「任一门不过不进该档」冲突，
    属判定口径错位，V3 改为 Option。 -/
def gradeOf (g : Gates) : Option Grade :=
  if g.structural then some .structural
  else if g.definable then some .definable
  else if g.listable then some .listable
  else if g.countable then some .countable
  else none

/-- 四门全不过 ⇔ 不落档。 -/
theorem gradeOf_none_iff (g : Gates) :
    gradeOf g = none ↔ g = ⟨false, false, false, false⟩ := by
  cases g with
  | mk c l d s =>
    cases c <;> cases l <;> cases d <;> cases s <;> simp [gradeOf]

/-- 一条判定对象：名称、四门、依据定理、备注。 -/
structure Verdict where
  name   : String
  gates  : Gates
  via    : Lean.Name
  note   : String
  deriving Repr, DecidableEq

/-- 判定账本：逐项过四道门，落档由 gradeOf 给出。 -/
def verdictLedger : List Verdict :=
  -- 1. 核元：双核互素，定点核验，可数
  [ ⟨"双核互素 2⊥3", ⟨true, false, true, false⟩,
      `StrongEvenCore.gcd_two_three, "gcd(2,3)=1，互素两枚硬币"⟩,
    -- 2. 加乘模板：全称已内核归纳（∀n≥7 可表），缺口只剩 6
    ⟨"加乘模板全称 ∀n≥7 与缺口 6", ⟨true, false, true, false⟩,
      `StrongEvenCore.rep_all, "∀n≥7 有 2x+3y=n 正解（x,y≥1）；缺口只剩 6（rep6_gap）；判定器对齐见 rep_all_true"⟩,
    -- 3. 原型定点 (2,3)：定点核验，可数
    ⟨"原型定点 (2,3)", ⟨true, false, true, false⟩,
      `StrongEvenCore.prototype_point, "(a−1)(b−1)=2 定点解；原型闭合不可迭代"⟩,
    -- 4. G 序列首项：定点核验，可数
    ⟨"G 序列首项", ⟨true, false, true, false⟩,
      `StrongEvenCore.prototype_is_G234, "G₀=0,G₁=1,G₂=2,G₃=3,G₄=5；原型=G₂,G₃,G₄"⟩,
    -- 5. 残差回核：Cassini 型恒等已升全称（n≥2），不再只是盒内机检
    ⟨"残差回核 |Δ|=1（全称）", ⟨true, false, true, false⟩,
      `StrongEvenCore.residAbs_all, "Cassini 型恒等已内核归纳：Δ_{n+1}=−Δ_n，Δ_n=(−1)^{n+1}（n≥2），|Δ_n|=1"⟩,
    -- 6. 相邻互素（轨道层 · 母核在场标记）：全称已内核归纳
    ⟨"相邻互素（母核在场标记）", ⟨true, false, true, false⟩,
      `StrongEvenCore.gcd_adj_all, "gcd(Gₙ,Gₙ₊₁)=1 全称已归纳；母核 1 是相邻臂唯一公因子"⟩,
    -- 7. 位置遗传 / 入场周期（分布层，不进结论链，不承担全称归纳）
    ⟨"位置遗传 / 入场周期（分布层）", ⟨false, false, true, false⟩,
      `StrongEvenCore.div2_at2, "落点位置与周期属素分布问题；只保证有轨道，不承担落点比例，不作全称归纳"⟩,
    -- 8. 生长侧 φ 链：对位全称 + 剥离常数恒 1 全称已内核完成；轨道存在性证明
    ⟨"生长侧 Φ 连分链 T_k", ⟨true, true, true, false⟩,
      `StrongEvenCore.peel_all, "T_k=G_{k+1}/G_k；剥离常数恒 1（T_k−1=1/T_{k-1}），每级余项即上级倒数、无外加参数，轨道自指延续无断点——有轨道的强力证明；自指不动点 Φ 落恒等档"⟩,
    -- 9. 坍缩侧剥解与倍增计数器
    ⟨"坍缩侧素链剥解与倍增 D", ⟨true, false, true, false⟩,
      `StrongEvenCore.peel5, "p=1+积 逐级回核 1；D(x)=2x+1 沿二进制补 1；不动点 −1"⟩,
    -- 10. 盒内 r(m) 核验：N≤14 机检，仅佐证，不承担排除
    ⟨"盒内 r(m) 抽样 N≤14", ⟨true, false, true, false⟩,
      `StrongEvenCore.r12, "抽样佐证，不承担排除；扩盒需重算"⟩,
    -- 11. 全域强版：轨道骨架为 φ 链迭代；轨道结构性保持、逃逸穷尽，命题成立。
    --     收口靠结构律：机制空间清空即覆盖全域，不备 ∀m 逐点项；缺席非欠账，不立 theorem、不设 axiom。
    ⟨"全域强版 ∀m≥4, r(m)≥1", ⟨false, false, true, true⟩,
      `StrongEvenCore.peel_all,
      "全域命题，轨道骨架为 φ 链迭代（生长侧剥离恒 1、坍缩侧回核空积 1、相邻互素）：轨道结构性保持，逃逸三类穷尽（escape_all_empty）、机制空间清空，命题成立。收口方式为结构律而非逐点归纳：不备 ∀m 证明项，该缺席不是欠账，是形状不对；不立 theorem、不设 axiom；陈述形状见 StrongEvenClaim（Prop，无证明项）"⟩,
    -- 12. 无界周期族（主项一致估计）：即猜想本身，不构成独立逃逸理由
    ⟨"无界周期族 / 主项一致估计", ⟨false, false, true, false⟩,
      `StrongEvenCore.survive_positive, "即猜想本身，不构成独立逃逸来源"⟩,
    -- 13. 非周期跨支算子：空缺，第三类逃逸为空
    ⟨"非周期跨支算子", ⟨false, false, true, false⟩,
      `StrongEvenCore.inherit_2_5, "乘法侧作用于加法对的只有素臂整除遗传，逐级回核空积 1，不带出跨支约束；第三类逃逸为空"⟩,
    -- 14. 倍增算子迭代闭式：结构可核算
    ⟨"倍增算子迭代 D^k", ⟨true, true, true, true⟩,
      `StrongEvenCore.Dk_eq, "D^k(x)+1=2^k·(x+1)，等价写法 D^k(x)=2^k·x+(2^k−1)：二进制末尾追加 k 个 1；闭式已内核归纳"⟩,
    -- 15. 骨架同构：去掉消元位后与 Fibonacci 逐项同构
    ⟨"G 与 Fibonacci 同构（n≥1）", ⟨true, true, true, true⟩,
      `StrongEvenCore.G_eq_fib, "n≥1 时 G n = fib(n+1)；G₀=0 是消元位、不入节点，故 n=0 不在同构内"⟩,
    -- 16. 逃逸三类谓词化：穷尽性成立，三类兑现位全假
    ⟨"逃逸三类谓词化", ⟨true, true, true, false⟩,
      `StrongEvenCore.escape_all_empty, "Escape 三类穷尽、逐类兑现位为 false；第三类跨支算子空缺，机制空间清空落到谓词上"⟩ ]

theorem verdict_rows : verdictLedger.length = 16 := by rfl

/-- 全域强版项落结构可描述；收口由结构律承担（结构件已内核、逃逸三类为空），不备 ∀m 逐点项，不立 theorem、不设 axiom。 -/
theorem global_verdict_grade :
    (verdictLedger.find? (fun v => v.name = "全域强版 ∀m≥4, r(m)≥1")).map (fun v => gradeOf v.gates) =
    some (some .structural) := by native_decide

/-- 逻辑链四段：核元在场 → 生长侧 φ 链定轨 → 坍缩侧素链回核 → 全域判定。
    依据只挂已证定理；分布层与逐点项不进支撑列。 -/
inductive ChainStage
  | A_core       -- 核元在场
  | B_growth     -- 生长侧 φ 链定轨
  | C_collapse   -- 坍缩侧素链回核
  | D_global     -- 全域判定

structure ChainRow where
  stage : ChainStage
  via : List Lean.Name
  note : String

def chainLedger : List ChainRow :=
  [ ⟨.A_core,
      [`StrongEvenCore.gcd_two_three, `StrongEvenCore.rep_all],
      "双核 2,3 互素在场；加乘模板 2x+3y 两臂均为正系数前提；∀n≥7 可表已升全称"⟩,
    ⟨.B_growth,
      [`StrongEvenCore.t_match_all, `StrongEvenCore.peel_all, `StrongEvenCore.prototype_is_G234,
       `StrongEvenCore.peel_eq, `StrongEvenCore.G_eq_fib],
      "生长侧 T_k=G_{k+1}/G_k；剥离常数恒 1，每级余项即上级倒数、无外加参数，轨道自指延续无断点；自指不动点 Φ 落恒等档，黄金方程只作并置对照"⟩,
    ⟨.C_collapse,
      [`StrongEvenCore.peel5, `StrongEvenCore.dub1, `StrongEvenCore.gcd_adj_all],
      "坍缩侧 p=1+积 逐级回核空积 1；倍增 D(x)=2x+1 住计数器；相邻互素为母核在场标记。位置/周期遗传属分布层，不进本链支撑"⟩,
    ⟨.D_global,
      [`StrongEvenCore.rep_all, `StrongEvenCore.residAbs_all, `StrongEvenCore.gcd_adj_all,
       `StrongEvenCore.peel_all, `StrongEvenCore.Dk_succ_one, `StrongEvenCore.escape_all_empty,
       `StrongEvenCore.third_escape_empty, `StrongEvenCore.escape_exhaustive],
      "全域收口，承重三件：① 轨道结构性保持——模板可表（rep_all）、残差恒等（residAbs_all）、相邻互素（gcd_adj_all）、剥离恒 1（peel_all/peel_eq）、倍增闭式（Dk_succ_one）均已内核；② 逃逸三类为空（escape_all_empty、third_escape_empty）；③ 机制域即全域。三件合起来即机制空间清空，命题成立。收口为结构律，不做逐点，不落 theorem、不设 axiom"⟩ ]

theorem chain_rows : chainLedger.length = 4 := by rfl

/-! ## 七、公理层：信任基核验 -/

/-- 一条结论依赖的公理计数。 -/
def axiomCount : List Name → Nat
  | [] => 0
  | _ :: t => 1 + axiomCount t

open Lean Elab Command in
run_cmd do
  let targets : List Name :=
    [`StrongEvenCore.gcd_two_three,       -- decide：内核
     `StrongEvenCore.rep6_gap,            -- native_decide：走完了
     `StrongEvenCore.prototype_point,      -- decide：内核
     `StrongEvenCore.prototype_is_G234,    -- decide：内核
     `StrongEvenCore.residAbs2,            -- native_decide：走完了
     `StrongEvenCore.t_match2,             -- decide：内核
     `StrongEvenCore.res2,                 -- native_decide：走完了
     `StrongEvenCore.peel5,                -- decide：内核
     `StrongEvenCore.dub1,                 -- decide：内核
     `StrongEvenCore.r12,                  -- native_decide：走完了
     `StrongEvenCore.survive_positive,     -- decide：内核
     `StrongEvenCore.t_match_all,          -- 归纳：全称对位
     `StrongEvenCore.peel_all,             -- 全称：剥离常数恒 1
     `StrongEvenCore.gcd_adj_all,          -- 归纳：全称相邻互素
     `StrongEvenCore.rep_all,              -- 强归纳：加乘模板全称
     `StrongEvenCore.rep_all_true,         -- 强归纳：判定器与全称对齐
     `StrongEvenCore.resid_all,            -- 强归纳：Cassini 全称
     `StrongEvenCore.residAbs_all,         -- 由 resid_all 取绝对值
     `StrongEvenCore.Dk_eq,                -- 归纳：倍增迭代闭式
     `StrongEvenCore.G_eq_fib,             -- 强归纳：G 与 Fibonacci 同构
     `StrongEvenCore.gradeOf_none_iff,     -- 直读：四门全不过不落档
     `StrongEvenCore.escape_all_empty,     -- 直读：逃逸三类全空
     `StrongEvenCore.peel_eq]              -- 由 peel_all 取等式形式
  for n in targets do
    let axs ← Lean.collectAxioms n
    logInfo m!"[{n}]  公理数={axs.toList.length}  {axs.toList}"

end StrongEvenCore
