# Crystallization thresholds for alternating Coulomb chains

**交替库仑链的全周期结晶阈值 · 研究预印本 · 2026-12-01**

Two species alternate in an ordered periodic chain. Like charges interact through $r^{-p}+r^{-1}$ and opposite charges through $r^{-p}-r^{-1}$, with $p>1$. Each cell contains a positive even number of particles with arbitrary positive gaps and prescribed mean spacing $1/\rho$. We study the density at which equal spacing minimizes the energy against every such cell. The Coulomb sum is taken in neighbor order.

[候选端点研究稿 PDF](endpoint-crossing/paper.pdf) · [新增结果及适用条件](endpoint-crossing/README.md) · [复算范围](endpoint-crossing/CHECKS.md) · [全构形定理 $p\ge2.85$](short-bonds/README.md)

定义 $L=\log 2$，$\zeta$ 为黎曼 zeta 函数，$\rho_c(p)$ 为等距链对所有偶数周期同时全局极小的临界密度。主结果如下。

| 指数或构形 | 项目结果 | 证明与验证材料 |
| --- | --- | --- |
| $p=2$，任意正偶数周期 | 精确值 $\rho_c=28\zeta(3)/\pi^4\approx0.345528255435$。每个固定偶数周期均有同一阈值，临界及以上唯一取到，低于临界可用二聚化扰动降能。 | [English paper](inverse-square/paper/threshold.pdf) · [中文证明](inverse-square/paper/Coulomb_Chain_Global_Exact_Threshold_ZH.md) · [原始坐标级 Lean 项目](inverse-square/README.md) |
| 每个实数 $p\ge 2.85$，所有正偶数周期、任意正间距 | 精确阈值 $\rho_c=\rho_*=[L/(p\zeta(p))]^{1/(p-1)}$。在此密度及以上，等距唯一最优。低于阈值，跨周期下确界为 $\zeta(p)\rho_*^p-L\rho_*$，有限周期不取到。 | [英文论文](short-bonds/paper.pdf) · [证明与核验](short-bonds/README.md) · [此前覆盖到 2.9 的版本](subcubic/README.md) |
| 精确公式的指数分界 | 成立的指数集为闭区间 $[p_\dagger,\infty)$，且 $r_2\le p_\dagger\le2.85$，其中 $r_2=2.798751679\ldots$。等价判据只需所有有理正间距的有限开链。 | [论文命题 3](short-bonds/paper.pdf) |
| $p=r_2$，有限开链 $1\le n\le7$ | 任意正间距的每粒子能量均不低于最佳等距晶体。奇数开链有两套区间覆盖实现。八粒子的任意间距情形仍开放。 | [证明与复算](endpoint-crossing/README.md) · [独立整数核验](endpoint-crossing/odd_integer.cpp) |
| $p=r_2$，受限几何下的任意偶数周期 | 一种电荷等距、另一种任意移动时下界成立。两种电荷都不等距时，另覆盖致密段与长隙的混排、带受控邻键的中等空隙及满足隔离条件的标记簇。 | [条件总表与开链版本](endpoint-crossing/README.md) · [致密段](endpoint-crossing/SURFACES.md) · [标记簇](endpoint-crossing/ISOLATED.md) |
| $2\le p\le2.81$，连续相邻的中性二聚体 | 只要每对内部键长不超过孤立最优键长的 $1.01$ 倍，任意两对之间的总相互作用严格为正。这排除了 $r_2\le p\le2.81$ 时这一类降至平衡晶体能量以下的竞争构形。 | [论文命题 4](short-bonds/paper.pdf) · [二聚体证书](short-bonds/dimers.py) |
| $p=2.79$ | 在 $\rho^{p-1}=0.198905$ 有一个可显式指定的有限偶周期严格优于等距链，因而 $\rho_c(2.79)>(0.198905)^{100/179}=0.4056784661787\ldots$。精确值仍待求。 | [构形和证明](subcubic/lower-279.zh.md) · [精确复算](subcubic/lower_279.py) |
| $p=3$、$p=4$ | 三次幂精确值为 $\sqrt{L/(3\zeta(3))}\approx0.438419224712052$，四次幂精确值为 $(L/(4\zeta(4)))^{1/3}\approx0.543003750762958$。此前的全周期上界分别为 $0.487532379168$ 和 $0.543040752482$。 | [新定理与适用范围](cubic-global/proof.zh.md) · [先前的四次幂区间与傅里叶障碍](quartic-endpoint/proof.zh.md) |
| $p\ge4$，最长间距不超过平均间距的 $7/2$ 倍，任意偶数周期 | 令 $t=1601/10000$。当 $\rho^{p-1}\ge4\zeta(4)t/[p\zeta(p)]$ 时，每粒子单向能量差除以 $\rho$ 至少为 $1/2000$ 乘以 $\langle (g_i-1)^2/g_i\rangle$，其中 $g_i$ 为间距与平均间距之比。四次幂从 $\rho=0.542996600498531\ldots$ 起适用。 | [最长间距定理与实指数推论](quartic-gap-bound/proof.zh.md) · [四次幂原始坐标级 Lean 证明](quartic-gap-bound/QuarticChain.lean) |
| $1<p<3$ 的长间距力 | 对每个 $T>0$，取任意满足 $g^{3-p}>3^{p+1}/(pT)$ 的正整数 $g$，在 $N=2g$ 的胞中只放一段长间距 $g$，其余间距为一。缩短长段会局部升高自由尺度能量 $TP_p-B$。这限定了三次幂证明中单调缩短步骤的适用范围。 | [命题 3](cubic-global/proof.zh.md) · [符号核验](cubic-global/CubicObstruction.lean) |
| $p\ge3$，部分构形 | 在单胞内至多四处间距大于最短间距时，所有偶数周期的精确阈值为 $\rho_*(p)$。在此密度及以上，短周期 $N=2,4,6,8$ 的全部正间距也已覆盖。 | [单个加长间距](single-gap/proof.zh.md) · [多个加长间距与短周期](sparse-gaps/proof.zh.md) |

At $p=2.85$, separation of neighboring short bonds controls the integrated energy change under a simultaneous cap. Two exact arithmetic covers verify the resulting two-gap inequality. Lean checks ten short-neighbor bounds and the cumulative finite-band inequalities. The complete infinite-chain argument is in the paper. The preceding subcubic paper gives a uniform integrated bound for closing a long gap at $p=2.9$. Two independent exact programs prove the four-gap inequality on its entire continuous box. The force partition also passes Lean kernel verification. The cubic proof treats gaps of any length and allows the mean spacing to vary. Lean verifies the Coulomb force bound on finite rectangles, the force sign for long gaps, and the complete periodic energy bound inside the absolute-gap interval $[3/4,8/5]$. Differentiation of the unrestricted periodic energy, integration along the gap changes, exponent comparison, and sharpness use the analytic proof. The inverse-square theorem and the earlier quartic bounded-gap theorem have end-to-end Lean proofs from ordered particle coordinates. The energy here counts right neighbors once. The two-sided convention in the inverse-square paper gives twice this energy and the same threshold.

## 文献与本项目的贡献

Bétermin、Knüpfer 和 Nolte 在模型（2.4）的定理 2.8 后讨论了向 $q=1$ 库仑尾推广的方向。Denisov 和 Denisova 更早已在相同物理模型中求出均匀链的自由平衡间距。2026 年 11 月 28 日的公开稿给出一般高密度充分条件、声子稳定阈值和单大空隙必要条件。本项目的高指数结果证明该必要条件在上述指数范围内也充分，允许所有正间距与任意偶数周期；平方反比结果则把已知的二粒子胞常数确定为每个偶数周期的全局阈值。

[2020 年期刊论文](https://doi.org/10.1007/s10955-020-02603-2) · [2003 年物理论文](https://doi.org/10.1103/PhysRevB.68.064301) · [2026-11-28 公开稿，固定版本](https://github.com/Dawninglsw/alternating-coulomb-chain/blob/30e7a316ba3135cded84e35ccc65e84be5ce17b2/paper/letter.tex) · [逐项文献对照和低指数二聚体界](prior-work.zh.md)

## 复算

有理数证书使用 Python 3 标准库。独立周期镜像复算使用 NumPy 和 SciPy。Lean 复算使用 Lean 4.19.0 和 mathlib4 的 v4.19.0，对应提交 c44e0c8ee63ca166450922a373c7409c5d26b00b。

```sh
bash endpoint-crossing/replay.sh quick
bash endpoint-crossing/replay.sh odd
python3 short-bonds/tail.py
python3 short-bonds/finite.py
python3 short-bonds/box.py
python3 short-bonds/dimers.py
python3 short-bonds/lean_data.py
bash short-bonds/replay.sh /path/to/mathlib4
OPENBLAS_NUM_THREADS=1 python3 short-bonds/coordinates.py
python3 subcubic/certificate.py
python3 subcubic/independent_box.py
python3 subcubic/lower_279.py
python3 subcubic/check_images.py
bash subcubic/replay.sh /path/to/mathlib4
python3 cubic-global/verify.py
python3 cubic-global/check_coordinates.py
bash cubic-global/replay.sh /path/to/mathlib4
python3 quartic-endpoint/verify.py
bash quartic-endpoint/replay.sh /path/to/mathlib4
python3 quartic-gap-bound/verify.py
bash quartic-gap-bound/replay.sh /path/to/mathlib4
```

[平方反比 Lean 的构建命令](inverse-square/README.md) · [任意实指数的长周期必要界](general-exponents/README.md) · [端点编译日志](quartic-endpoint/lean.log) · [上一版高指数证明](high-exponents/proof.zh.md) · [稀疏构形的独立整数复算](sparse-gaps/README.md)

**稿件与工具说明。** 本项目以研究预印本形式发布。OpenAI Codex 参与数学推导、稿件撰写、计算证书生成及 Lean 形式化。本版给出候选端点的有限开链和受限几何结论。允许全部正间距与全部偶数周期的充分范围仍为 $p\ge2.85$。指数分界位于 $[r_2,2.85]$，其确切位置及较低指数的完整阈值分类仍待解决。
