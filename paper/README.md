# Research note

[English PDF](sigma4-en.pdf) · [日本語 PDF](sigma4-ja.pdf) · [English source](sigma4-en.tex) · [日本語のソース](sigma4-ja.tex)

Both editions use [layout.tex](layout.tex) and [references.tex](references.tex). To build them, run these commands from the repository root with Tectonic and the required TeX packages available.

```sh
cd paper
tectonic sigma4-en.tex
tectonic sigma4-ja.tex
```

The fonts are Liberation Serif, Noto Sans and DejaVu Sans Mono. The Japanese edition additionally uses Noto Serif CJK JP and Noto Sans CJK JP. The included PDFs can be read offline.

[Two small examples in Python](../proof/examples.py) · [Full proof](../proof/forest.md) · [Verification record](../records/README.md)
