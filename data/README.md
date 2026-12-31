# Data for the main proof

The four compressed files in this directory suffice for the proof with 3,515,085 primes. From the repository root run `bash verify.sh unpack` to decompress and check them, or `bash verify.sh restore` to also reconstruct the rows. All generated files go under `work/forest/`. A matching row file is reused. The two selection files each contain 502,187 lines. The script joins the decompressed text in numerical order. The two manifests here refer to **uncompressed** files.

| File | Bytes after expansion | Contents |
|---|---:|---|
| `bases.p64.xz` | 28,120,680 | 3,515,085 strictly increasing odd primes, from 11 to 39,999,865,705,853 |
| `exponents.e32.xz` | 11,076,092 | 2,769,023 counts including zeros, with 1,754,379 positive |
| `selection.groups.1.xz` + `selection.groups.2.xz` | 34,295,040 | 1,004,374 lines of text giving the selected supports |
| `factors.rows` (reconstructed) | 129,530,676 | 32,382,669 odd factors, with multiplicity |

- Binary files are headerless, little-endian, unsigned. `p64` contains 64-bit primes. `e32` uses 32-bit counts indexed by the ascending list of primes $`q\le 200\,000\,000`$ with $q\equiv1\pmod8$. Counts refer to the entire table.
- Each ASCII line of `selection.groups` is a label $q$ followed by space-separated **zero-based** row indices. They must represent its complete support with multiplicity one per listed row. The bipartite graph on the rows and these labels must be acyclic.
- Each 32-bit word in `factors.rows` gives an odd factor in its low 31 bits. The highest bit marks the last factor in the row. Include one additional factor 2 in every row.

[SHA256SUMS](SHA256SUMS) checks the decompression and [ROWS.sha256](ROWS.sha256) checks the reconstruction. They identify the exact data. The mathematical checks are separate. The [C++ program](../verification/recount.cpp) needs only the bases, the rows and the selected supports once reconstruction is complete. The [Python program](../verification/variance.py) checks consistency with the exponent table as well.

## 日本語

4ファイルから検算を始められる。選択した行の表は前半と後半に分かれ、検査時に自動でつなぎ合わせる。`bash verify.sh restore` で因数表まで復元し、`bash verify.sh full` で全行を検算する。行番号は0始まり。各行では奇因子だけを記録し、因子2を一つ補う。別証明の806万573個の素数の表は[再生成](../generation/README.md)が必要である。
