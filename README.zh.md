# 非平面空间曲线上的有理距离

[English](README.md) · [英文预印本](manuscript/paper.pdf) · [论文源文件](manuscript/paper.tex) · [Lean 命题与边界](lean/README.md) · [Lean 验收文件](lean/Acceptance.lean) · [论文复编](manuscript/BUILD.md)

三维欧氏空间里，一条几何不可约、非平面的实代数曲线只要含有无限多个两两距离为有理数的点，它的复射影闭包的普通次数就只能是 **5 或 9**。两个次数都能达到。这里给出完整纸面论证及部分 Lean 核验，稿件尚未经同行评审。

## 结果与条件

* 定理 1、2 证明次数结论、光滑有理共形提升及外加点限制。提升次数分别为 6、10。每条符合条件的曲线上有唯一的极大无限有理距离集。没有预设有理参数、亏格或次数上限。
* 定理 8、11 及命题 10 给出实共形类型、标记点与尺度的判别。在符合条件的曲线中，五次曲线按相似变换只有一类，九次的相似类由非负有理数和无穷标记。同一形状的尺度也会影响距离的有理性。
* 推论 12 针对已有无限多个点落在某条代数曲线上的有理距离集，给出覆盖总次数的最优上界 9。第 8 节末尾推广到任意充分大的点集时，另用弱 Bombieri–Lang 假设和 [Zhang–Yang 的覆盖及扩张结果](https://hexagonmath.org/2612.01740v1)。一般稠密性和覆盖问题没有在这里得到无条件解决。
* 五次例来自 [Qiu 式 (47)](https://arxiv.org/pdf/2608.23529v1#page=21)。已在曲线上时，Zhang–Yang 命题 4.2 的证明提供可无条件使用的偶重论证。辅助三次映射和谱曲线多项式的前作见第 6.4 节。本文着重研究两条直线上的平方截面、特殊投影中心、九次距离模型及几何与算术分类。未作绝对优先权声明。

## 复验

从仓库根目录运行。Linux 下使用 Bash、Python 3 和 Lean 4.33.1，Lean 部分无需第三方包。

```sh
bash lean/verify.sh --fresh
```

脚本会故意提交一次放宽了界的答案，预期出现一次类型不匹配。最后应有 `Kernel replay passed.` 和 `Done.`。两条例子的有理距离和射影截面点数有直接证明。一般曲线的排除定理有明确输入，从几何曲线得到这些输入仍依赖纸证。详见 [Lean 逐项说明](lean/README.md)。

符号交叉检验使用 Python 3.11 或更高版本和 SymPy 1.14.0，请保持断言开启。

```sh
python -m pip install -r checks/requirements.txt
python -B checks/models.py
python -B checks/marked.py
python -B checks/inversion.py
```

脚本核对坐标、前作换参、矩阵、标记后全部 25 个系数和一次直接反演。式 (1) 取参数 0、1 得到原点和 $(-11,10,-2)/9$，距离为 $5/3$。以第二个点为中心作单位反演得到相似不变量 $4232/3$。所有计算使用精确算术。论文复编和样式校验见 [BUILD.md](manuscript/BUILD.md)。Linux 上可在复编之前用 `sha256sum -c SHA256SUMS` 核对交付文件。

## 贡献与许可

人类研究者发起并指导项目。OpenAI Codex 完成数学推导、文献查找、写作、代码及内部复核，包括九次例子的前期研究。原创代码和 Lean 源码按 MIT 许可，原创文字按 CC BY 4.0 许可，适用范围、署名和第三方例外见 [NOTICE.md](NOTICE.md)。
