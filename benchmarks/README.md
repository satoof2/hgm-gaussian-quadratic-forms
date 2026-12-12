# Numerical experiments / 数値実験

Run these commands at the repository root after installing the Python package. The last three commands write measurements to standard output.<br>
Pythonパッケージを導入後、リポジトリ直下で実行します。後半の3コマンドは測定値を標準出力に書き出します。

```sh
python -m benchmarks.check_results
python -m benchmarks.benchmark_radial
python -m benchmarks.benchmark_transport
python -m benchmarks.experiment_stability
```

## Table 1 / 表1

Each row covers 100 inputs, half with repeated eigenvalues. The criterion is absolute error at most $10^{-10}$ against a numerical reference. One case in dimension seven was withheld because of reference uncertainty. It remains in the denominator.

各次元100問のうち50問は重複固有値を含みます。数値参照値との絶対差が $10^{-10}$ 以下の件数を示します。7次元の1問は参照値の不確かさから判定を保留し、分母に含めています。

| Column / 列 | Calculation / 計算 | Data / データ |
|---|---|---|
| Fixed | Fixed-grid inversion / 固定格子反転 | [imhof](results/detail.csv) |
| Adaptive | Adaptive inversion / 適応反転 | [adaptive](results/adaptive.csv) |
| Direct | Initialization at target / 目標点で初期化 | [init](results/detail.csv) |
| Full | Full radial transport / 全系の放射方向輸送 | [full](results/detail.csv) |
| Reduced | Reduced radial transport / 縮約系の放射方向輸送 | [reduced](results/detail.csv) |

The checker counts passes in detail.csv and reads the adaptive totals from a separate run. It compares the resulting rows with both papers. Agreement with the reference differs from satisfying the stopping rule. Of 292 adaptive passes, 209 also met both change criteria. See [selection data](results/selection.csv).

検算プログラムはdetail.csvから合格数を数え、適応法については別の実行の集計値を読み、両原稿と照合します。適応法で参照値に一致した292問のうち、二つの変化量の基準も満たしたのは209問です。

## Table 2 / 表2

The [main run](results/inversion.csv) compares revised grid search (new), the earlier search (old), direct initialization (init), standard reduced HGM (reduced) and reduced HGM with a second calculation (checked). Use the [separate run](results/inversion-50.csv) for dimension 50, where normal and high each have three seconds. The main run shared three seconds between the two calculations. Never pair times across runs.

[主測定](results/inversion.csv)では改良探索（new）、旧探索（old）、直接初期化（init）、通常縮約（reduced）、再検査込みの縮約（checked）を比較します。50次元では通常計算（normal）と高精度計算（high）に各3秒を与えた[別測定](results/inversion-50.csv)を使います。主測定では2回合算で3秒でした。異なる測定の時間を組み合わせません。

| Column / 列 | Meaning / 意味 |
|---|---|
| id, tol | Input and absolute error target / 入力と絶対誤差目標 |
| workers, ms | Concurrent inputs and median time in milliseconds over seven runs / 同時処理する入力数と7反復の時間中央値（ミリ秒） |
| passed | All seven results within tolerance, excluding uncertain references / 参照保留を除き7回全てで精度達成 |
| stop, both | Change checks passed where applicable, and intersection with passed / 適用対象での変化量検査の合格と、精度も満たした場合 |
| cap, timeout | Search limit and time limit / 探索上限と時間超過 |

The checker joins by input within each dimension at 1e-10 and takes the median of per-input time ratios. Standard pairs require passed for both methods. Checked pairs require both for each method. The latter test changes the HGM initialization settings and keeps the ODE tolerances fixed.

検算では目標1e-10で次元ごとに同じ入力を対応させ、各入力の反転時間を縮約時間で割った値の中央値を求めます。通常比較は両方式の passed、再検査比較は両方式の both を要求します。縮約の再検査では初期化の設定を変え、ODEの許容差は維持します。

## Crossing and stability / 境界横断と安定性

The crossing comparison fixes x at 4 and varies y/x from 2 to 5.5 across two interior rays. The reported time includes setup. Compare the [timings](results/summary.csv) with the [accuracy checks](results/checks.csv). The [stability experiment](results/stability.csv) varies x at fixed y/x and tests both directions.

境界横断では x を4に固定し、y/x を2から5.5まで動かして内部境界を2本横断します。時間には準備も含めます。安定性実験では y/x を固定し、x を増減させて両方向を比較します。

The scripts rerun radial, transport and stability experiments. The 400-input comparison and the interpolation comparison are supplied as recorded results only.<br>
放射方向輸送、経路輸送、安定性の実験は再実行できます。400問の比較と区分的補間との比較は測定済みデータを収録しています。これら二つの実験を最初から再実行するプログラムは含みません。
