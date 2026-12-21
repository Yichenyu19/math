# 中文稿构建

使用 XeLaTeX、AMS-LaTeX、fontspec、Latin Modern 和 Computer Modern 字体，另需要系统字体 Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans Mono。有正确配置的 TeX Live 格式后，在此目录运行：

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

也可从仓库根目录运行随附脚本。此命令不更改全局设置。

```sh
bash Greaves/paper-zh/rebuild-offline.sh Greaves/paper-zh main.tex greaves-zh-build
```

输出目录须不存在。英文稿也有[对应脚本](../paper/rebuild-offline.sh)。构建与编号核查记录见 [evidence/manuscript-build](../evidence/manuscript-build/README.md)。
