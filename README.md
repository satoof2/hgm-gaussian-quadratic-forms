# Holonomic Gradient Method for the Joint Distribution of Gaussian Quadratic Forms

**Author / 著者**　[satoof2](https://github.com/satoof2)

[English paper (PDF)](paper/en/main.pdf) · [English source](paper/en/main.md) · [日本語論文 (PDF)](paper/ja/main.pdf) · [日本語原稿](paper/ja/main.md)

## Why compute a joint distribution?

Two tests use the same sample. Each rejects 5% of the time under the null. **How often does at least one reject?** If both tests always reject together, the answer is 5%. If they are independent, it is 9.75%. The joint distribution tells us what happens for the statistics we actually use.

Consider two statistics of a standard Gaussian vector G. The first sums the squared coordinates. The second gives more weight to some directions through a symmetric positive definite matrix B. For critical values x, y, the probability that neither test rejects is

> F(x, y) = Pr{GᵀG ≤ x, GᵀBG ≤ y}

The overall rejection probability is 1 − F(x, y). In the [four-dimensional example](examples/joint_test.py) with B = diag(1, 1, 3, 3), setting both tests to 5% gives an overall level of **6.94%**. Setting each to about **3.54%** brings the overall level to 5%.

Finding such critical values requires evaluating the same joint distribution at multiple points. The holonomic gradient method (HGM) carries the probability and auxiliary quantities from one point to the next by solving differential equations. The implementation takes the distinct eigenvalues of B and their multiplicities.

In the centered Gaussian case, this is a natural extension of the HGM of [Koyama and Takemura (2016)](https://doi.org/10.1007/s00180-015-0625-3) from the distribution of one weighted sum of chi-square variables to the joint distribution of two quadratic forms sharing the same Gaussian vector.

**Main results.** Theorem 1 gives a rational differential system. Theorem 2 establishes complete integrability within each sector between eigenvalue rays. Theorem 4 explains why continuity alone does not determine the state across an interior ray. The crossing algorithm obtains additional data by quadrature.

**Supporting results.** Theorem 3 supplies initial values and Theorem 5 establishes global holonomicity in the distributional sense. Section 9 treats radial reduction and error amplification. Sections 10 and 11 report numerical experiments and the scope of the Lean proofs.

**Single queries.** In dimensions 3 and 7, reduced HGM was faster than our revised adaptive inversion on all 68 inputs passing both accuracy and change checks. Direct initialization at the target was usually faster than adding transport. In the separate 50-dimensional run, inversion beat standard reduced HGM on all 100 inputs.

**Numerical limits.** Exact path independence within a sector does not ensure stable backward integration. In the seven-dimensional crossing experiment, piecewise interpolation was faster than HGM. See the [experiment guide](benchmarks/README.md) for the comparison conditions.

## ガウス二次形式の同時分布に対するホロノミック勾配法

### なぜ同時分布を計算するのか

同じ標本に二つの検定を適用します。帰無仮説が正しいとき、それぞれの検定が棄却する確率は5%です。**少なくとも一方が棄却する確率は何%でしょうか。** 必ず同時に棄却するなら5%、独立なら9.75%です。実際の検定でこの確率を求めるには、二つの統計量の同時分布を使います。

標準ガウスベクトル G の各成分の平方和と、正定値対称行列 B で方向ごとに重みを付けた平方和を考えます。棄却点をそれぞれ x, y とすると、どちらも棄却しない確率は

> F(x, y) = Pr{GᵀG ≤ x, GᵀBG ≤ y}

です。したがって、少なくとも一方が棄却する確率は 1 − F(x, y) です。B = diag(1, 1, 3, 3) とした[4次元の例](examples/joint_test.py)では、各検定の有意水準を5%にすると全体では **6.94%** になります。各検定を約 **3.54%** に調整すると、全体で5%になります。

このような棄却点を探すには、同じ行列 B に対する同時分布を複数の点で評価します。ホロノミック勾配法（HGM）では、ある点の確率と補助量を初期値として微分方程式を解き、次の点の値を求めます。実装では B の相異なる固有値と各重複度を指定します。

本手法は、[Koyama と Takemura（2016）](https://doi.org/10.1007/s00180-015-0625-3) のホロノミック勾配法の自然な拡張です。中心ガウスの場合に、カイ二乗変数の重み付き和の分布から、同じガウスベクトルに基づく二つの二次形式の同時分布へ計算対象を広げます。

**主定理**　定理1で有理係数の微分方程式系を導き、定理2で固有値の境界線に挟まれた各領域内の完全可積分性を示します。定理4は、内部の境界線を越える際に連続性だけでは状態が一意に決まらない理由を明らかにします。実装では不足する情報を数値積分で補います。

**補足結果**　定理3は初期値の構成、定理5は超関数の意味での大域的ホロノミーを扱います。第9節で放射方向の縮約と誤差増幅を解析し、第10節で数値実験、第11節でLeanによる形式化の範囲を示します。

**単点評価**　3・7次元で精度と変化量の条件を両方式が満たした68例では、全例で縮約HGMが今回の改良適応反転より高速でした。一方、目的点の直接初期化は多くの例で輸送を加えるより高速でした。50次元の別測定では全100例で反転が通常の縮約HGMを上回りました。

**数値計算上の限界**　領域内で厳密解が経路に依存しなくても、逆方向の輸送では誤差が増幅し得ます。7次元の境界横断実験では区分的補間の方が高速でした。[実験ガイド](benchmarks/README.md)に比較条件をまとめています。

## Quick start / 実行方法

Use a Python virtual environment. The pinned environment was tested on Python 3.15.2.<br>
Pythonの仮想環境を使います。依存パッケージの固定版はPython 3.15.2で検証しました。

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python -m pip install -e .
python examples/joint_test.py
python examples/radial.py
python examples/crossing.py
python -W error -m unittest discover -s tests
python -m benchmarks.check_results
```

In radial.py, the first column of the state array is the CDF along y = 3.5x. The crossing.py example crosses y = 3x at fixed x = 4.<br>
radial.py の状態配列の第1列が直線 y = 3.5x 上の同時分布関数です。crossing.py では x = 4 に固定して境界 y = 3x を横断します。

```python
from hgm import radial_grid

states = radial_grid([5., 7., 9.], 3.5, (1, 3, 4, 7), (1, 2, 1, 3))
print(states[:, 0])  # [0.21363233 0.39391820 0.56071022]
```

## Builds / ビルド

[Lean sources](lean/HGM.lean) require Lean via elan and network access for dependencies. The [audit](lean/CheckModules.lean) checks the axioms of all imported HGM declarations, including private helpers, and resolves the names in Section 11.<br>
Leanの形式証明にはelanと依存ライブラリを取得するネットワーク接続が必要です。[検査プログラム](lean/CheckModules.lean)は非公開の補題も含む全HGM宣言の公理依存と、第11節に掲載した宣言名を確認します。

```sh
(cd lean && python3 bootstrap.py && lake build && lake env lean CheckModules.lean)
```

The [fixed-y example](lean/HGM/Examples/ThreeSystem.lean) derives both branches of the three-dimensional system. The [reference proofs](lean/HGM/Reference/) include [bivariate CDF inversion](lean/HGM/Reference/DirichletIntegral.lean) and the [direction density formula](lean/HGM/Reference/DirectionReference.lean).<br>
[固定 y の例](lean/HGM/Examples/ThreeSystem.lean)では3次元の両領域の系を導出しています。[参照式の証明](lean/HGM/Reference/)には[二変量CDF反転](lean/HGM/Reference/DirichletIntegral.lean)と[方向密度の式](lean/HGM/Reference/DirectionReference.lean)が含まれます。

To regenerate both PDFs, use Node.js, npm, Chrome or Chromium and Japanese fonts. Set CHROME_PATH to override the browser location.<br>
日英のPDF生成にはNode.js、npm、ChromeまたはChromium、日本語フォントを使います。ブラウザの実行ファイルは環境変数CHROME_PATHで指定できます。

```sh
(cd paper && npm ci && npm run build)
```
