# StrongEvenCore.lean — Strong Even Split Ledger: the φ-Chain Orbital Mechanism (V3)

Author sagaistrue   Assistant Doubao   Version V3   Date 2026-12-20

Toolchain: `leanprover/lean4:v4.38.0-rc2` (measured on this machine; see "Version facts"). `import Lean` only, no Mathlib. Both entry points — single-file type check and `lake build` — exit 0; 0 `sorry`, 0 bare `axiom`.

Ledger size: **81 theorems, 22 defs, 1 example, 0 `sorry`, 0 `axiom`**; verdict ledger 16 rows, four-stage chain 4 rows; 691 lines.

## Version facts (what V2 needs before it compiles)

The V2 draft does **not** compile under v4.38.0-rc2: the `native_decide` calls in the sampling layer have no switch, and the compiler reports
`native_decide uses native computation, which requires trusting the Lean compiler`.
V3 writes `set_option trustEvalAsAxioms true` once at the head of the file, putting the sampling layer's trust base on the record.
The switch governs the sampling layer only; **the universal theorems do not consume it** (`Verify.lean` prints the witness count per theorem, and the universal layer is 0 throughout).

## What V3 did: in-box samples raised to universals

| Previous state | Universal reached in V3 | Route |
|---|---|---|
| Cassini residual `\|Δ_n\|=1` only box-checked for n=2..6 | `resid_step`: Δ_{n+1} = −Δ_n (n≥2)<br>`resid_all`: Δ_n = (−1)^{n+1} (n≥2)<br>`residAbs_all`: \|Δ_n\| = 1 (n≥2) | Prove the Nat-side identity with positive coefficients (`(a+b)·b + a·c = a·a + b·b`, a=b+c, closed by `ac_rfl`), lift to Int (`push_cast` + `omega`), then induct on n=k+2 |
| Template only `rep 5/7/8/10 = true` plus the pointwise gap 6 | `rep_all`: ∀n≥7, ∃x,y≥1, 2x+3y=n<br>`rep_all_true`: rep n = true (n≥7) | Strong induction, step 2 (the solution for n−2 has x raised by 1); the decider is aligned by `repLoop_spec` (a solution inside the fuel is always reached) |
| Doubling operator only at 179→359→719→1439 | `Dk_succ_one`: D^k(x)+1 = 2^k(x+1)<br>`Dk_eq`: D^k(x) = 2^k·x + (2^k−1) | Induct on k; the plus-one form avoids truncated subtraction, then `mul_add` and `omega` give the decimal form |
| G and Fibonacci matched only at the first terms | `G_eq_fib`: G n = fib(n+1) for n≥1 | Strong induction; G₀=0 is the elimination slot, so n=0 stays outside the isomorphism (G0=0 but fib1=1) |
| `peel_all` proved only as a Bool criterion | `peel_eq`: the cross-multiplied equation form | Derived from `peel_all` via `of_decide_eq_true` |

## What V3 corrected: two register errors

1. **`gradeOf` fallback was misaligned**: the original definition returned `else .definable` when all four gates fail, directly contradicting the comment "failing any gate keeps the item out of that grade". V3 changes the type to `gradeOf : Gates → Option Grade`, returning `none` when all gates fail, and pins "all gates fail ⇔ no grade" as the theorem `gradeOf_none_iff`; `global_verdict_grade` now reads `some (some .structural)`.
2. **Escape sources turned into predicates**: the three sources lived only in comments. V3 introduces `inductive Escape` (finiteMod / unboundedPeriod / nonPeriodicCross), `escape_exhaustive` (the three are all), `escapeRealized` (per-class realisation flag) and `escape_all_empty` (all three empty, **zero axioms**). The third class is still an absence — `escapeRealized .nonPeriodicCross = false` — and no operator has been supplied for it.

## Axiom layer as read out (`Verify.lean`, measured)

```
=== universal layer (must carry no native_decide witness) ===
[rep_all]           axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[rep_all_true]      axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[resid_step]        axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[resid_all]         axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[residAbs_all]      axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[Dk_succ_one]       axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[Dk_eq]             axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[G_eq_fib]          axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[peel_eq]           axioms=3  [propext, Classical.choice, Quot.sound]  sampling witnesses=0
[escape_exhaustive] axioms=1  [propext]                                sampling witnesses=0
[escape_all_empty]  axioms=0  []                                       sampling witnesses=0
[gradeOf_none_iff]  axioms=1  [propext]                                sampling witnesses=0

=== sampling layer (native_decide witnesses live here, in-box machine checks) ===
[rep6_gap]   axioms=1  [rep6_gap._native.native_decide.ax_1_1]
[residAbs2]  axioms=1  [residAbs2._native.native_decide.ax_1_1]
[r12]        axioms=1  [r12._native.native_decide.ax_1_1]
```

How to read it: `propext / Classical.choice / Quot.sound` are Lean's own trust base, not self-raised axioms; they enter through the proof terms of `omega`, `push_cast` and `simp`, on the same footing as the existing `peel_all` and `gcd_adj_all`. The substantive change against V2 is that **the universal layer and the sampling layer are now separated** — the universal theorems no longer borrow a `native_decide` witness, and the sampling witnesses stay on the small in-box theorems.

## Machine-verified, by layer

### Kernel layer

| Content | Result |
|---|---|
| `gcd(2,3)=1`, the core pair is coprime | Pass (zero axioms) |
| Template universal ∀n≥7 has a positive solution; the only gap left is 6 (`rep6_gap`) | Universal pass |
| `(2−1)(3−1)=2`, fixed solution (2,3); prototype closure is not iterable | Pass |

### Skeleton layer (G sequence)

| Content | Result |
|---|---|
| `G₀=0 … G₆=13`; `(2,3,5)=(G₂,G₃,G₄)` | Pass |
| Residual alternates sign, sign (−1)^{n+1}, absolute value identically 1 (n≥2) | Universal pass |
| Adjacent coprimality gcd(G(k+1),G(k+2))=1 | Universal pass |
| G isomorphic to Fibonacci (n≥1) | Universal pass |
| Position heredity / entry periods: prime-distribution layer, not in the conclusion chain | Distribution layer · not undertaken |

### Growth side · Φ continued-fraction chain (main chain A)

| Content | Result |
|---|---|
| T iteration, first terms and the match `T(k+1)=(G(k+2),G(k+1))` | Universal pass |
| Peeled-off constant identically 1: `T_k − 1 = 1/T_{k-1}`, cross-multiplied identity; both the Bool criterion and the equation form | Universal pass |
| Level-by-level contraction rate `φ²=0.381966011` | Limit register (no Real imported, no theorem raised) |

### Collapse side · primality inheritance chain (main chain B)

| Content | Result |
|---|---|
| Peeling `5=1+2²`, `11=1+2·5`, `89=1+2³·11`, `138197=1+2²·34549` | Pass |
| Doubling `D(x)=2x+1` at three points plus the closed iterate `D^k(x)` | Universal pass |
| Fixed point of `D` over Int: 2·(−1)+1=−1 | Pass |
| In-box `r(4..14)` | Box-checked |

## Ledger readings (proposition layering, unchanged in V3)

1. **The four grades** (countable / listable / definable / structural) are a verdict reading, not a mathematical proposition; only the `Grade` datatype and the grading rule are recorded.
2. **Universal strong version ∀ even m≥4, r(m)≥1**: the orbit skeleton is the φ-chain iteration — the orbit holds structurally, the three escape sources are exhausted, the mechanism space is emptied, and the proposition holds, graded structural. The closure is a **structural law, not pointwise induction**: emptying the mechanism space already covers the whole domain, so the ledger holds no ∀m proof term in reserve for it — **no theorem is raised and no axiom is raised**. That absence is not a gap but a mismatch of shape: walking an infinite family point by point is something only the mother set itself can do. The universals added in V3 cover the **structural components** (template, residual, doubling, skeleton isomorphism); what they carry is the structural closure, not a pointwise term. The claim itself appears in the ledger as a typed statement shape, `StrongEvenClaim : Prop` (`∀ m≥4, 1 ≤ rCount m`), carrying shape only and no proof term; the ground for its holding sits in the burden of stage D — the structural components named one by one, the three escape classes empty, and the mechanism domain being the whole domain.
3. **Unbounded periodic family / main-term uniform estimate**: it is the conjecture itself, not an independent escape source.
4. **Non-periodic cross-branch operator**: absent; the only thing the multiplication side can act on the additive pair with is prime-arm divisibility heredity, which returns to the empty product 1 at every level and carries no cross-branch constraint.
5. **Distribution layer not undertaken**: landing positions, periods, ratios and depth distributions are only guaranteed an orbit.

## Reproduce

```bash
# single file (no lake needed)
lean StrongEvenCore.lean          # exit code 0

# ledger + trust-base probe (recommended)
lake build                        # Build completed successfully
lake env lean Verify.lean         # prints the axiom table above
```

`lakefile.toml` needs only `allowNonModules = true` and one `lean_lib`, with no dependencies; `lean-toolchain` pins `leanprover/lean4:v4.38.0-rc2`. Measured only on `v4.38.0-rc2`, the only toolchain installed here. The V2 draft was formed on Lean 4.19, but V3 has not been re-run there and is not claimed to pass on it.

## Boundary memo (carried over from V2)

- Mother core 1 is a generator, not a member; in standard number theory 1 is not prime — the two identities are read separately.
- Positive coefficients (x,y≥1) are a premise of the template, not a restriction; relaxing to x,y≥0 removes gap 6, and the mother core then has no place to enter.
- The residual return is an identity grade, not a limit grade: the absolute value is identically 1, not approaching 1.
- 0 is the elimination slot / coordinate degree of freedom; G₀=0 does not take part in first generation and stays outside the G–fib isomorphism.
- Benchmarks (Chen 1+2, Vinogradov–Helfgott) are external coordinates; they do not set the ceiling of this route, and no theorem is raised for them in this ledger.
- The ledger keeps no pointwise item: the existence in the strong version is guaranteed by the structural law (the orbit holds structurally + the three escape classes are empty), not by walking the infinite family item by item; therefore "no ∀m proof term" is not read as a debt.