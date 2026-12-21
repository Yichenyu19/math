# 复现说明

[English](REPRODUCTION.md) · [项目首页](README.zh.md)

请从仓库根目录的新检出开始，记录 `git rev-parse HEAD`，并使用项目锁定的工具链。Windows 下可将 `python3` 换成 Python 3.11 或更新版本的可执行文件。

## 有限域 Bateman–Horn

[分项目复现说明](finite-field-prime-values/verification/reproducibility.md)使用 Lean 4.34.1 和固定 Mathlib。单个二次式使用 `+VerifyBH:olean` 目标，并运行 `leanchecker --fresh`。较大的 CP20 草稿仍使用 `CP20.lean` 的短入口，二者数学范围不同。

## Cohn 与 Valtr

两个项目固定 Lean 4.24.0 和 Mathlib。进入各自 `formalization` 目录后运行 `lake exe cache get` 和 `python3 replay.py`。复放脚本会使用 `--trust=0`、检查公理输出，并运行 Lean 内核 replay。

## Kronecker

进入 `Kronecker/formalization` 运行 Lean replay，再进入 `Kronecker/computation` 运行 `node verify.mjs` 和 `node jacobi-trudi.mjs`。两套程序使用不同的精确计算路线。

## Latin tableaux

进入 `LTC/lean`，使用 Lean 4.34.1 严格编译两个文件，然后从根目录运行两项 Python 检查。有限反例使用列表模型，原始关系定义的全部对应关系仍未形式化。

## Greaves

Greaves 固定 Lean 4.34.1 和锁定的 Mathlib 版本，复现需要 Bash、Python 3、Elan 和 GNU coreutils。请阅读项目的构建说明及第三方材料说明。

## 论文排版与完整性

Cohn、Valtr、Kronecker 使用 pdfLaTeX、BibTeX 和三次 pdfLaTeX。有限域单式论文、一般有限域研究稿和 LTC 论文各自包含完整源文件。GitHub 上的 PDF 是公开阅读版本，重排产生的二进制时间戳可能不同。

根目录的 `PUBLIC_SHA256SUMS.txt` 覆盖除清单自身外的跟踪文件。运行 `python3 check_release.py` 可以核对 Git 对象和工作区字节。