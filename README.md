# FiniteCertificates

两个可直接在 Lean 中调用的整数引理，分别用于零一矩阵的行列式估计和一整族幂表达式的互素判定。项目使用 Lean 4.36.0，Mathlib 固定在 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

## 用法

```lean
import FiniteCertificates
open FiniteCertificates

example (r : ℕ) (hr : 0 < r) (h6 : r % 6 = 0) :
    Nat.Coprime (2^r+2) 1594325 :=
  coprime_pow_add_two (m:=318860) (w:=79715) hr h6 (by decide +kernel)

example (M : Matrix (Fin 12) (Fin 12) ℤ)
    (entries : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.det.natAbs ≤ 4050 :=
  Nat.le_of_lt_succ (binary_det_lt M entries)
```

## 行列式界

`binary_det_lt` 证明任意 12 阶零一矩阵的行列式绝对值小于 4051。这个界可用于排除大模数整除非零行列式，未声称最优。`det_nonzero_mod` 允许模数为任意大于等于 4051 的自然数，无须素性条件。

对矩阵 M 加上一行一列得到 13 阶符号矩阵 A，使得 det A = (−2)¹² det M。若 A 的前两行内积绝对值至多为 3，将其余各行乘 16，再按内积符号加减前两行。每个新行的范数平方至多为 3296。若内积绝对值大于 3，只需把第二行乘 13 再加减第一行的四倍，范数平方至多为 1989。两种情况下分别对变换后的 Gram 矩阵估计行列式。全部估计和最终比较均使用整数。

## 互素判据

`checkPeriod k m w` 是布尔检查器。给定奇数 k，检查下列条件。

- w 为奇数，m 整除 6⁶⁴w。
- 2ᵐ 模 k 等于 1 模 k。
- gcd(2ʷ + 1, k) = 1。

可取 2 在模 k 下的一个正周期 m，再从 m 中除去所有 2 和 3 的因子得到 w。若上述条件通过，`coprime_pow_add_two` 同时保证对所有正六倍数 r 有 gcd(2ʳ + 2, k) = 1。失败只表示这组参数未能给出证书。无需向 Lean 提供 k 的素因数分解。快速幂会先展开 50 层二分递推，较小的周期可避免构造完整的幂。

证明中若 p 是公素因子，则 −2 在模 p 下的阶整除 r−1。另一方面，(−2)ʷ 的阶整除 6⁶⁴。因 r−1 与 6 互素，(−2)ʷ 必等于 1 模 p，和最后一个条件矛盾。

## 复编

```sh
git clone --single-branch --branch lean-finite-certificates https://github.com/STARDUSTLC666/STARDUSTLC666.git FiniteCertificates
cd FiniteCertificates
lake exe cache get
lake build
lake env lean Examples.lean
sha256sum -c SHA256SUMS
```

[Examples.lean](Examples.lean) 包含正例、检查失败示例和三项公理依赖检查。核验输出保存在 [Verification.log](Verification.log)。本项目只依赖 Mathlib 及其上游库，未调用外部数值程序作为证明依据。

STARDUST · 使用 AI 辅助开发 · [Apache-2.0](LICENSE)
