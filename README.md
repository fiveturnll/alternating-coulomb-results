# Crystallization thresholds for alternating Coulomb chains

**交替库仑链的全周期结晶阈值 · 研究预印本 · 2026-11-30**

Two species alternate in an ordered periodic chain. Like charges interact through $r^{-p}+r^{-1}$ and opposite charges through $r^{-p}-r^{-1}$, with $p>1$. Each cell contains a positive even number of particles with arbitrary positive gaps and prescribed mean spacing $1/\rho$. We study the density at which equal spacing minimizes the energy against every such cell. The Coulomb sum is taken in neighbor order.

定义 $L=\log 2$，$\zeta$ 为黎曼 zeta 函数，$\rho_c(p)$ 为等距链对所有偶数周期同时全局极小的临界密度。主结果如下。

| 指数或构形 | 项目结果 | 证明与验证材料 |
| --- | --- | --- |
| $p=2$，任意正偶数周期 | 精确值 $\rho_c=28\zeta(3)/\pi^4\approx0.345528255435$。每个固定偶数周期均有同一阈值，临界及以上唯一取到，低于临界可用二聚化扰动降能。 | [English paper](inverse-square/paper/threshold.pdf) · [中文证明](inverse-square/paper/Coulomb_Chain_Global_Exact_Threshold_ZH.md) · [原始坐标级 Lean 项目](inverse-square/README.md) |
| 每个实数 $p\ge3$，所有正偶数周期、任意正间距 | 精确阈值 $\rho_c(p)=\rho_*(p)=[L/(p\zeta(p))]^{1/(p-1)}$。在阈值及以上，等间距在每个周期唯一最优。低于阈值时，跨所有周期的下确界为 $\zeta(p)\rho_*^p-L\rho_*$，只能由周期趋于无穷的构形逼近。 | [三次幂自由尺度证明与跨指数推论](cubic-global/proof.zh.md) · [中文 PDF](cubic-global/proof.zh.pdf) · [核验记录](cubic-global/checks.txt) |
| $p=3$、$p=4$ | 三次幂精确值为 $\sqrt{L/(3\zeta(3))}\approx0.438419224712052$，四次幂精确值为 $(L/(4\zeta(4)))^{1/3}\approx0.543003750762958$。此前的全周期上界分别为 $0.487532379168$ 和 $0.543040752482$。 | [新定理与适用范围](cubic-global/proof.zh.md) · [先前的四次幂区间与傅里叶障碍](quartic-endpoint/proof.zh.md) |
| $p\ge4$，最长间距不超过平均间距的 $7/2$ 倍，任意偶数周期 | 令 $t=1601/10000$。当 $\rho^{p-1}\ge4\zeta(4)t/[p\zeta(p)]$ 时，每粒子单向能量差除以 $\rho$ 至少为 $1/2000$ 乘以 $\langle (g_i-1)^2/g_i\rangle$，其中 $g_i$ 为间距与平均间距之比。四次幂从 $\rho=0.542996600498531\ldots$ 起适用。 | [最长间距定理与实指数推论](quartic-gap-bound/proof.zh.md) · [四次幂原始坐标级 Lean 证明](quartic-gap-bound/QuarticChain.lean) |
| $1<p<3$ 的长间距力 | 对每个 $T>0$，取任意满足 $g^{3-p}>3^{p+1}/(pT)$ 的正整数 $g$，在 $N=2g$ 的胞中只放一段长间距 $g$，其余间距为一。缩短长段会局部升高自由尺度能量 $TP_p-B$。这限定了三次幂证明中单调缩短步骤的适用范围。 | [命题 3](cubic-global/proof.zh.md) · [符号核验](cubic-global/CubicObstruction.lean) |
| $p\ge3$，部分构形 | 在单胞内至多四处间距大于最短间距时，所有偶数周期的精确阈值为 $\rho_*(p)$。在此密度及以上，短周期 $N=2,4,6,8$ 的全部正间距也已覆盖。 | [单个加长间距](single-gap/proof.zh.md) · [多个加长间距与短周期](sparse-gaps/proof.zh.md) |

The cubic proof treats gaps of any length and allows the mean spacing to vary. Lean verifies the Coulomb force bound on finite rectangles, the force sign for long gaps, and the complete periodic energy bound inside the absolute-gap interval $[3/4,8/5]$. Differentiation of the unrestricted periodic energy, integration along the gap changes, exponent comparison, and sharpness use the analytic proof. The inverse-square theorem and the earlier quartic bounded-gap theorem have end-to-end Lean proofs from ordered particle coordinates. The energy here counts right neighbors once. The two-sided convention in the inverse-square paper gives twice this energy and the same threshold.

## 文献与本项目的贡献

Bétermin、Knüpfer 和 Nolte 在模型（2.4）的定理 2.8 后讨论了向 $q=1$ 库仑尾推广的方向。Denisov 和 Denisova 更早已在相同物理模型中求出均匀链的自由平衡间距。2026 年 11 月 28 日的公开稿给出一般高密度充分条件、声子稳定阈值和单大空隙必要条件。本项目的高指数结果证明该必要条件在上述指数范围内也充分，允许所有正间距与任意偶数周期；平方反比结果则把已知的二粒子胞常数确定为每个偶数周期的全局阈值。

[2020 年期刊论文](https://doi.org/10.1007/s10955-020-02603-2) · [2003 年物理论文](https://doi.org/10.1103/PhysRevB.68.064301) · [2026-11-28 公开稿，固定版本](https://github.com/Dawninglsw/alternating-coulomb-chain/blob/30e7a316ba3135cded84e35ccc65e84be5ce17b2/paper/letter.tex) · [逐项文献对照和低指数二聚体界](prior-work.zh.md)

## 复算

有理数证书使用 Python 3 标准库。独立周期镜像复算使用 NumPy 和 SciPy。Lean 复算使用 Lean 4.19.0 和 mathlib4 的 v4.19.0，对应提交 c44e0c8ee63ca166450922a373c7409c5d26b00b。

```sh
python3 cubic-global/verify.py
python3 cubic-global/check_coordinates.py
bash cubic-global/replay.sh /path/to/mathlib4
python3 quartic-endpoint/verify.py
bash quartic-endpoint/replay.sh /path/to/mathlib4
python3 quartic-gap-bound/verify.py
bash quartic-gap-bound/replay.sh /path/to/mathlib4
```

[平方反比 Lean 的构建命令](inverse-square/README.md) · [任意实指数的长周期必要界](general-exponents/README.md) · [端点编译日志](quartic-endpoint/lean.log) · [上一版高指数证明](high-exponents/proof.zh.md) · [稀疏构形的独立整数复算](sparse-gaps/README.md)

**稿件与工具说明。** 本项目以研究预印本形式发布。OpenAI Codex 参与数学推导、稿件撰写、计算证书生成及 Lean 形式化。此前精确解已覆盖 $p\ge224/55$，本次新增 $3\le p<224/55$。低于三次幂的完整分类仍待解决。二聚体比较把单大空隙下界开始精确的指数分界夹在约 $2.798751679$ 与 $3$ 之间。
