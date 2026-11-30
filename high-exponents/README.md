# 交替库仑链：四次幂上界与 49/12 端点证书

完整中文推导见 [本轮证明](proof.zh.md)，插值余项和跨指数引理所据的前稿在 [基础引理](lemmas.zh.md)。两个指数的全部频率区间、四次幂方法障碍和不同比较类的结论均在中文稿中单列。

## 精确算术

只需 Python 3 标准库。在解压目录运行 `python3 verify.py`。它从两级有理舍入重建下界，使用 Machin 公式、对数级数、有限和及积分尾界，逐段以 Bernstein 系数验证严格正性，并定界指定非零频率的障碍。`python3 export_coefficients.py` 从同一组有理下界重建 `ChainData.lean`，系数逐项乘十的十次方后向下取整。

## Lean 的范围和复算

使用 Lean 4.19.0，官方源提交 `6caaee842e9495688c1567e78c0e68dbb96942aa`。mathlib4 v4.19.0 对应 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。将 Lean 和 Lake 加入 PATH，在有 mathlib 缓存的环境执行 `bash replay_lean.sh /path/to/mathlib4`。新安装的 mathlib 可先在其根目录执行 `lake exe cache get`。所有源文件在临时构建目录依次重新编译，信任级别为 0。实际日志在 `lean-replay.log`。

- `ChainArithmetic.lean` 由内核约化核对五段变换后系数的正性及两个右端点，七个计算定理的公理清单为空。
- `ChainReal.lean` 在任意实数变量上证明代换和区间覆盖，给出两条对整个闭区间成立的定理。
- `ChainObstruction.lean` 证明候选点的实数谱表达式在指定频率严格为负，推出全域非负命题为假，并证明零一占位能量所用的三角函数不等式。
- 五个实数定理使用 mathlib 的标准基础公理 `propext`、`Classical.choice`、`Quot.sound`。文件均无 `sorry`、`admit` 或自定义公理。解析谱与有理多项式的比较、有限开链极限及物理主定理仍以论文推导给出。

## 独立数值核对

`python3 physical_checks.py` 使用 NumPy 和 SciPy，以实际坐标和周期像求和比较 176 个有限周期构形。`python3 occupancy_checks.py` 枚举适用条件下长度不超过 14 的 1342 个占位集合。`python3 analytic_crosscheck.py` 使用 mpmath 的多对数和积分，核对不同于证书的傅里叶表达。这些程序均有单独日志。复算浮点检查时可设置 `OPENBLAS_NUM_THREADS=1`，末位随数值库版本可能略变。

## 完整性

本目录的 `SHA256SUMS` 给出证明稿、代码和日志的 SHA-256。可在本目录运行 `sha256sum -c SHA256SUMS`。
