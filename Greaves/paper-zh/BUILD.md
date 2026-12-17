# 中文稿构建

使用 XeLaTeX、AMS-LaTeX、fontspec、Latin Modern 和 Computer Modern 字体，另需要系统字体 Noto Serif CJK SC、Noto Sans CJK SC、DejaVu Sans Mono。有正确配置的 TeX Live 格式后，在此目录运行：

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

也可从仓库根目录用随附脚本在不更改全局设置的情况下编译：

```sh
bash paper-zh/rebuild-offline.sh paper-zh main.tex /tmp/greaves-zh-build
```

输出目录须不存在。英文有对应的 paper/rebuild-offline.sh。构建与编号核查记录见 [evidence/manuscript-build](../evidence/manuscript-build/README.md)。
