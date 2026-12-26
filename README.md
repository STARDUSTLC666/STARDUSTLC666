# ModularCubeCover

用 Lean 4 验证有限子集和避开若干模素数禁值的充分条件。只依赖 Mathlib，不要求用户安装其他研究项目。

## 能解决什么问题

给定 D 个任意自然数权重和一组大于 3 的素数，目标是选出非空下标集合 S，使权重和加一不被其中任何一个素数整除。零权重和重复权重都允许。

例如，对任意 13 个自然数，都存在一个非空子集，使其和加一与 43 × 47 × 53 × 59 互素。四个素数各需至多 3 个有理仿射超平面。12 个超平面无法在避开原点的同时覆盖十三维零一立方体的全部其他顶点。Examples.lean 的第一个例子给出对应的 Lean 证明。

这是存在性判据。若总层数达到或超过维数，判据没有结论。库没有实现枚举或提取具体子集的算法。

## 使用

这是一个独立分支。克隆时请指定分支名，仓库默认分支是作者的个人主页。

环境为 Lean 4.36.0，Mathlib 固定在版本 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。首次使用需要下载依赖。保留项目中的 lake-manifest.json 即可采用验证时的版本。

```sh
git clone --single-branch --branch lean-modular-cube-cover https://github.com/STARDUSTLC666/STARDUSTLC666.git ModularCubeCover
cd ModularCubeCover
lake exe cache get
lake build
lake env lean Examples.lean
```

如已有相同版本的 Mathlib 项目，也可以把 ModularCubeCover.lean 和 Examples.lean 放在项目根目录中，先编译库文件再运行示例。

```lean
import ModularCubeCover
open Finset ModularCubeCover

example (w : Fin 6 → ℕ) :
    ∃ S : Finset (Fin 6), S.Nonempty ∧ Nat.Coprime 175 (1 + ∑ i ∈ S, w i) := by
  exact exists_coprime_subset (N:=175) (d:=5) w (by decide)
    (by decide +kernel) (by decide +kernel)
```

## 主要接口

| 名称 | 结论 |
| --- | --- |
| `exists_avoiding_subset` | 若素数集合 P 的总代价小于维数，存在一个非空子集同时避开全部禁值 |
| `exists_coprime_subset` | 对正整数模数 N 使用同一判据，各素因子只计算一次 |
| `layers_of_scaled_weights` | 提供一个缩放倍数和除一项外的有符号权重，可直接证明更小的层数上界 |
| `three_layers` | 在十三维，任意素数 p ≥ 43 只需三层 |
| `layer_count` | 允许为每个素数单独提供有理仿射超平面族 |
| `affine_cover` | 避开空集并覆盖所有非空顶点所需的仿射超平面个数至少为维数 |

在 `cost d p` 和 `layerCost d p` 中，实际维数 D 等于 d+1。一般估计先判断 (D+1)^(D+1) 是否严格小于 (2^D p)²。若成立，零一矩阵的行列式界保证一层足够。否则对模 p 的非零倍数取平均，得到 ⌊d(p+1)/(4p)⌋+1 层。十三维且 43 ≤ p < 12868 时，`cost` 把这项上界改进为 3。

## 证明思路

每个非空子集对应零一立方体上的一个非零顶点。若全部候选都被某个素数拦住，就可把各素数的覆盖合并。把所有仿射形式相乘并在立方体上取交错和，低于 D 次的项全部抵消。若只有原点未被覆盖，交错和却非零，故总代价至少为 D。

十三维的改进来自两个居中代表的绝对值较大者。两项权重非零且不互为正负时，这个最大值在非零倍数上的平均值为 (p+1)/3。允许把这项作为一个自由坐标，另外十二项的绝对值之和可以严格小于 3p。把自由坐标两侧的等差层逐一对齐，得到三个不经过原点的有理超平面。

## English

A Lean 4 library for modular subset-sum avoidance. Given arbitrary natural weights and a finite set of primes above three, it proves the existence of a nonempty subset whose weight sum is never congruent to minus one at those primes, provided the total certified layer count is below the dimension. It also gives a coprimality formulation and a sharper bound for dimension thirteen. The bound is sufficient and the library does not compute a witness.

The source is on the dedicated `lean-modular-cube-cover` branch. See `Examples.lean` for both interfaces and `Verification.log` for the compiler and axiom checks.

Developed with AI assistance. See LICENSE for Apache-2.0 terms.
