# ガウス二次形式の同時分布に対するホロノミック勾配法

**要旨**　同一の標準ガウスベクトルから作る二つの二次形式が、それぞれの閾値以下になる確率を考える。第一形式が二乗ノルムであるとき、第二形式の相異なる固有値ごとに3成分を用いる有理係数系を構成し、制約消去後の平坦性を証明する。内部境界では連続性だけでは局所解に自由度が残る。重み付き方向密度を用いて不足するデータを補う。数値実験では初期化と輸送の費用を分け、境界横断を伴わない経路でも生じる誤差増幅を調べる。

## 1. はじめに

一方の閾値を固定して他方を変えるとき、現在の状態から次の確率を求められるだろうか。定理1は各領域内で二つの偏導関数を与え、定理2は厳密な輸送の経路独立性を保証する。定理4は境界で失われる情報を特定する。この三つを主結果とし、定理3では初期値の構成、定理5では大域的な分布としての性質を論じる。

## 2. 先行研究

Shephard [1] は二つのガウス二次形式の同時特性関数を反転した。Koyama と Takemura [2] は単一の重み付き和を半径方向に輸送した。本稿では二つの閾値が同じガウス座標を共有する。方向分解には Dirichlet スプラインの理論 [3,4] を使う。式 (4) は [3, Theorem 3.1] で形状を $a+e_i$ として部分積分すれば得られ、式 (5) は一変量反転式 [5] の節点微分からも導ける。ここでは方向の方程式と閾値微分を結合し、領域間の輸送に必要なデータを明示する。

## 3. 設定と記号

$Z\sim N_n(0,I_n)$、$X=Z^TZ$、$Y=Z^TBZ$ とする。実対称正定値 B の相異なる固有値を $0<\lambda_1<\dots<\lambda_k$、重複度を $n_i\ge1$ とし、$k\ge2$ とする。直交変換後、各固有空間の座標の二乗和 $R_i$ は独立な $\chi^2_{n_i}$ であり、$X=\sum R_i,\ Y=\sum\lambda_i R_i$ である。

| 記号 | 定義 |
|---|---|
| $a_i,A$ | $n_i/2,\ \sum a_i=n/2$ |
| $p,P_n$ | 自由度 n のカイ二乗密度と CDF |
| $z,\Omega_j$ | $y/x,\quad x>0,\ \lambda_j x<y<\lambda_{j+1}x$ |
| $F,G_i$ | $E[H],\ E[R_iH]$。$H=1_{X\le x}1_{Y\le y}$ |
| $T_i,S_i,M_i$ | $\partial_xG_i,\ \partial_yG_i,\ \partial_{xy}G_i$ |
| $W_i,D$ | $R_i/X,\ Y/X=\sum\lambda_iW_i$ |
| $g_i,g$ | $E[W_i1_{D\in ds}]=g_i(s)ds,\ g=\sum g_i$ |

### L1　方向分解と正則性への準備

$R_i=r w_i$、$w_k=1-\sum_{i<k}w_i$ のヤコビアンは $r^{k-1}$。密度は $p(r)$ と $\Gamma(A)\prod_i w_i^{a_i-1}/\prod_i\Gamma(a_i)$ の積になる。従って X と W は独立である。単体内部の D は勾配が非零のアフィン関数であり、座標の一つを D に変えて積分すると $g_i\in L^1$ を得る。単体境界には確率質量がない。特に $\int g_i=a_i/A$、$\sum\lambda_i g_i(s)=s g(s)$ がほとんど至る所で成り立つ。

$(r,s)\mapsto(r,rs)$ のヤコビアン r を使うと、分布の意味で
$$
 f=F_{xy}=p(x)g(z)/x,\qquad M_i=p(x)g_i(z).
$$
また $r_s=\min(x,y/s)$ と置くと
$$
 F=\int_{\lambda_1}^{\lambda_k}P_n(r_s)g(s)\,ds,\qquad
 G_i=\int_{\lambda_1}^{\lambda_k} g_i(s)\int_0^{r_s} r p(r)\,dr\,ds.
$$
したがって正の象限で
$$
 T_i=xp(x)\int_{s<z}g_i(s)\,ds,\qquad
 S_i=\int_{s>z}\frac{y}{s^2}p(y/s)g_i(s)\,ds. \tag{1}
$$
実際、正の象限のコンパクト集合では上限の差分商は一様有界で、切替点は s の零集合である。優収束により一階微分とその連続性が従う。F も同様である。

## 4. 有理係数系の閉性

**定理 1.** 各 $\Omega_j$ 上で
$U=(F,T_1,\ldots,T_k,S_1,\ldots,S_k,M_1,\ldots,M_{k-1})^T$
は実解析的であり、次の $3k$ 成分の斉次線形系 $U_x=P U,\ U_y=Q U$ を満たす。以下の略記のうち $M_k,b,c,f$ は状態の線形結合であり、$h$ は状態に依存しない係数である。
$$
 M_k=\frac{\sum_{i<k}(z-\lambda_i)M_i}{\lambda_k-z},\quad
 b=\frac{\sum_i T_i}{x},\quad c=\frac{\sum_i\lambda_i S_i}{y},\quad
 f=\frac{\sum_iM_i}{x},\quad h=\frac{A-1}{x}.
$$
$$
\begin{aligned}
 F_x&=b,& F_y&=c,\\
 T_{i,x}&=a_i b-T_i/2-\lambda_iM_i,&T_{i,y}&=M_i,\\
 S_{i,x}&=M_i,& S_{i,y}&=(a_i c-S_i/2-M_i)/\lambda_i,\\
 M_{i,x}&=(h-1/2)M_i-zM_{i,y},&
 M_{i,y}&=(a_i f-hM_i)/(\lambda_i-z).
\end{aligned}\tag{2}
$$
最後の行は実装では $i<k$ に適用する。

**証明.** $\sum R_i=X$ と $\sum\lambda_iR_i=Y$ より、閾値で重みを評価して $\sum T_i=xF_x,\ \sum\lambda_i S_i=yF_y$。L1 から $\sum M_i=xf,\ \sum\lambda_iM_i=yf$。後二式が消去式を与える。

$R_i$ の密度を $q_i$ とすると $(r q_i)'=(a_i-r/2)q_i$。閾値変数のコンパクト台を持つ滑らかな試験関数と H を先に積分してから r で部分積分する。試験関数との積分は滑らかで有界、$r q_i$ はゼロで $O(r^{a_i})$、無限遠で指数減衰するため境界項は消える。$\partial_{R_i}H=-(\partial_x+\lambda_i\partial_y)H$ より
$$
 G_i=2a_iF-2T_i-2\lambda_iS_i.
$$
x、y、xy でそれぞれ分布微分すると T,S の式と
$$
 M_{i,x}+\lambda_i M_{i,y}=a_i f-M_i/2 \tag{3}
$$
を得る。一方 L1 と $p'/p=h-1/2$ より $z$ を固定した微分は $(\partial_x+z\partial_y)M_i=(h-1/2)M_i$。この操作は $(x,z)$ 座標で局所可積分関数 $g_i(z)$ を固定するため、事前にその微分可能性を仮定しない。(3) との差で (2) が従う。

正則性を確認する。(2) を $(x,z)$ 座標に戻し p で割ると
$$
 g_i'(z)=\frac{a_i\sum_l g_l(z)-(A-1)g_i(z)}{\lambda_i-z}. \tag{4}
$$
各開区間で右辺は局所可積分であり、分布解には局所絶対連続な代表がある。解析係数の線形常微分方程式の解なのでこの代表は実解析的である。よって M も解析的で、F,T,S の連続な代表は (2) により連続な分布一階導関数を持つため古典解になる。各点の近傍でまず x、次に y に沿う解析係数の線形 ODE を解けば、初期値とパラメータへの解析的依存から U 全体の解析性が従う。分母 $x,y,\lambda_i,\lambda_i-z$ はいずれも領域内で非零である。□

**系 1.** F の全偏導関数は $\mathbb R(x,y)$ 上で U の成分が張る空間に入る。(2) と積の微分則による帰納法で従う。したがって各領域内の関数芽は D-finite で、微分の張る空間の次元は高々 $3k$。これは最小次元や境界を含む分布の消去イデアルの決定までは含まない。

## 5. 完全可積分性

**定理 2.** 任意の上記パラメータに対して
$$
 P_y-Q_x+PQ-QP=0
$$
が有理行列の恒等式として成立する。各 $\Omega_j$ で任意の初期ベクトルの輸送は経路に依存しない。

**証明.** 確率解を特定せず、任意の消去後の状態を考える。まず M を k 成分に戻す。(4) の右辺の係数行列を $C(z)$ とすると、M ブロックの系は $(x,z)$ 座標で
$$
 \partial_x|_z M=(h-1/2)I M,\qquad \partial_z|_x M=C(z)M.
$$
第1行列は x のみのスカラー行列、第2行列は z のみの行列なので混合微分が可換である。制約 $L=\sum(\lambda_i-z)M_i$ は
$$
 \partial_z L=-\sum M_i+\sum_i(a_i\sum_l M_l-(A-1)M_i)=0,
 \qquad \partial_x|_z L=(h-1/2)L.
$$
よって $L=0$ は保存される。消去式はこの部分空間を最初の $k-1$ 成分で表す可逆な座標であり、任意の初期値で消去後の系も両微分が可換となる。特に消去した成分にも (3) が成立する。

残りは (2) による形式的な全微分を $D_x,D_y$ と書く。$D_y b=\sum M_i/x=f$、$D_x c=\sum\lambda_i M_i/y=f$ なので F の曲率はゼロ。各 i について
$$
\begin{aligned}
 D_yD_xT_i&=a_i f-M_i/2-\lambda_iD_y M_i=D_x M_i=D_xD_yT_i,\\
 D_xD_yS_i&=(a_i f-M_i/2-D_xM_i)/\lambda_i=D_yM_i=D_yD_xS_i.
\end{aligned}
$$
両式で (3) を使った。全行で任意の状態に対する差がゼロであるから行列恒等式を得る。領域は開凸集合であるため、平坦な線形系の平行移動は単連結性により経路に依存しない。□

## 6. 重み付き方向密度による初期化

**定理 3.** $s\in(\lambda_1,\lambda_k)\setminus\{\lambda_i\}$、$L_0=\lambda_k-\lambda_1$、$d_l=(s-\lambda_l)/L_0$、$b_l(t)=1+itd_l$ とする。複素冪には右半平面の主値を使う。このとき
$$
 g_i(s)=\frac{a_i}{\pi L_0}\int_0^\infty
 \operatorname{Re}\left[b_i(t)^{-1}\prod_l b_l(t)^{-a_l}\right]dt. \tag{5}
$$
積分は絶対収束する。(5) を先に各 s で計算し、L1 と (1) に代入すれば各開領域で全初期成分を得る。

**証明.** $V_i=R_i/2,\ B_0=\sum V_i$ とすると $V_i$ は独立な形状 $a_i$、尺度1のガンマ変数で、$B_0$ は W と独立である。実数直線上の有限測度
$$
 \mu_{i,s}(E)=E[V_i1_{\{B_0(s-D)/L_0\in E\}}]
$$
を考える。フーリエ変換の符号を負として各ガンマ積分を評価すると
$\widehat\mu_{i,s}(t)=a_i b_i^{-1}\prod_l b_l^{-a_l}$ を得る。期待値と積分の分離は $E[V_i]=a_i<\infty$ による。変換は原点付近で有界、無限遠で $O(|t|^{-A-1})$ である。有限測度のフーリエ反転により連続密度を持ち、その原点での値は (5) の右辺の $L_0$ 倍である。

この値を $L_0g_i(s)$ と同定する。$g_i$ を支持の外でゼロとして、$B_0=r$ の下で変数変換すると
$$
 \frac{\mu_{i,s}([-\epsilon,\epsilon])}{2\epsilon}
 = L_0 E\left[\frac{1}{2\eta}\int_{s-\eta}^{s+\eta}g_i(v)\,dv\right],
 \qquad \eta=\frac{L_0\epsilon}{B_0}.
$$
定理1 により s 近傍で $g_i$ は連続である。小さい $\eta$ では平均は局所上限で抑えられ、$\eta\ge\eta_0>0$ なら $\|g_i\|_1/(2\eta_0)$ で抑えられる。優収束で主張が従う。外側の s 積分は L1 の非負可積分密度を扱うため、固有値上での (5) の値や s と t の積分順序の交換を要しない。□

**系 3.** 積分区間を $[\epsilon,T]$ に制限したときの切り捨て誤差は
$$
 \frac{a_i}{\pi L_0}\left(\epsilon+
 \frac{T^{-A}}{A|d_i|}\prod_l|d_l|^{-a_l}\right)
$$
以下である。$|b_l|\ge\max(1,t|d_l|)$ による。この評価は固定 s での積分の両端に限られる。固有値に近づくと劣化し、離散化・丸め・外側求積の誤差は含まない。

## 7. 内部特異境界の局所構造と条件付き接続

**定理 4.** $1<j<k$、$x>0$ を固定し、$u=y/x-\lambda_j$ とする。

1. 消去前の M の正則特異系の留数は階数1で、固有値は 0 と $\rho=A-a_j-1\ge0$（重複を許す）である。各片側の局所解は可積分である。
2. 確率解の F,T,S は境界を越えて連続である。両側の局所的な M を可積分関数として指定すると、片側の F,T,S の値からこれらを一意に絶対連続に接続できる。定理3 は必要な M を与える。
3. 固定 x の方程式、保存制約、F,T,S の連続性のみでは反対側の局所解は一意に決まらない。$\rho>0$ なら M の連続性を追加しても、連続な接続が一つ存在する限り一意ではない。

**証明 4a（指数）.** (4) を M に適用し $\mathbf1$ を全成分1の列とすると
$$
 \frac{dM}{du}=\left(\frac{R}{u}+B_1(u)\right)M,\qquad
 R=e_j\big((A-1)e_j^T-a_j\mathbf1^T\big).
$$
$B_1$ は他の行からなる解析行列である。$R^2=\rho R$ で、両側に少なくとも1座標ずつあるので $A-a_j\ge1$。$\rho=0$ なら R は非零の二乗零行列である。

局所解の形を確認する。片側で $t=|u|$ とし符号を解析項に吸収する。$t^p\sum_{m\ge0}v_m t^m$ の係数方程式は
$$
 ((p+m)I-R)v_m=\sum_{l=0}^{m-1} B_l v_{m-1-l},
$$
ここで $B_l$ は符号を吸収した解析項の係数。$p=\rho,v_0=e_j$ では全ての正の次数で可逆なので解 $V=t^\rho(e_j+O(t))$ がある。$\rho>0$ なら他の先頭ベクトルは $\ker R$ の基底に取る。$p=0$ の正の次数の障害は $\rho$ が正整数のときの $m=\rho$ だけである。その場合は解に $cV\log t$ を加え、非対数部の右辺から $cV$ の係数を引く。像の補空間が $\mathbb R e_j$ なので c を選んで障害を消せる。$\rho=0$ では $\ker R$ の基底に加え、$Rw=e_j$ を満たす w を先頭にとり、$V\log t$ を加えると零次も満たす。いずれも必要な本数の独立解が得られる。

級数の収束は、十分大きな m で逆行列のノルムが $O(1/m)$ になることから従う。実際、解析項の収束半径より小さい r を取り $\sum_l\|B_l\|r^l<\infty$ とする。$r^m\|v_m\|$ は以前の最大値に $O(1/m)$ を掛けた量と、対数補正に由来する有界な項の和で抑えられる。先に V、次に補正を持つ解にこの評価を適用すると係数列は重み付きで有界となり、$t<r$ で収束する。従って最悪でも対数発散であり局所可積分である。共鳴時の対数係数はゼロでもよい。

**証明 4b（接続）.** L1 と (1) より F,T,S は連続である。$W_*=(F,T,S)^T$ と書くと、(2) の y 方向の式は
$$
 \frac{dW_*}{du}=C_0(u)W_*+D_0M(u)
$$
となる。具体的には右辺の各ブロックは $xc,\ xM_i,\ x(a_i c-S_i/2-M_i)/\lambda_i$ である。$y=x(\lambda_j+u)>0$ なので $C_0$ は境界を含む小閉区間で連続、$D_0$ は定数である。積分因子となる斉次系の基本行列を $\Phi$ とすると
$$
 W_*(u)=\Phi(u)\left[\Phi(u_0)^{-1}W_*(u_0)+
 \int_{u_0}^u\Phi(v)^{-1}D_0M(v)\,dv\right].
$$
右辺は絶対連続で一意であり、確率解と両側で一致する。M の一点での値は不要である。

**証明 4c（不足する情報）.** 反対側だけに 4a の V を任意倍して加える。定理2 の保存量は片側で一定で、$t\to0$ の極限では $\lambda_j-z\to0$ と他成分の消失によりゼロになる。従って制約を保つ。4b の差分を境界のゼロ値から解けば F,T,S の連続性も保つ。$\rho>0$ なら V 自体も境界で消失し、$\rho=0$ では有限部が変わる。この自由度は局所方程式に関するもので、指定した確率分布の非一意性を意味しない。□

**系 4（局所安定性）.** 長さ $\ell$ の接続区間で $K=\sup\|C_0\|$ とする。同じ係数で初期値と M を変えた二解には Grönwall の不等式から
$$
 \|\Delta W_*\|_\infty\le e^{K\ell}
 \left(\|\Delta W_*(u_0)\|+\|D_0\|\,\|\Delta M\|_{L^1}\right)
$$
が成り立つ。M 自体の領域内輸送の増幅や、数値解の離散化誤差は別途評価が必要である。

## 8. 全平面におけるホロノミック性

**定理 5.** 設定は 定理1 と同じとする。確率で定義した F を負の閾値も含む $\mathbb R^2$ 上の分布とみなす。$D_2=\mathbb C[x,y]\langle\partial_x,\partial_y\rangle$ と書く。このとき

1. $D_2 F\simeq D_2/\operatorname{Ann}_{D_2}(F)$ はホロノミックである。$G_i,T_i,S_i,M_i$ も全平面でホロノミック分布である。
2. $D_2 F$ のホロノミックランクは高々 $3k$ である。この上界は個々の開領域の関数芽を別々に数えたものではなく、単一の大域分布 F の消去イデアルに対するものである。

### 証明 5a　被積分分布とその消去作用素

積分変数を $w\in\mathbb R^n$ とし、$q_1(w)=w^Tw,\ q_2(w)=w^TBw$、$H_0$ を Heaviside 関数とする。局所可積分関数
$$
 u(x,y,w)=(2\pi)^{-n/2}e^{-q_1(w)/2}
 H_0(x-q_1(w))H_0(y-q_2(w))
$$
を考える。$0\le F\le1$ かつ $F=\int u\,dw$ である。Heaviside 関数の原点での値は分布に影響しない。

$D_{n+2}$ の次の作用素が生成する左イデアルを I とする。
$$
\begin{aligned}
 L_x&=(x-q_1)\partial_x,\qquad L_y=(y-q_2)\partial_y,\\
 L_l&=\partial_{w_l}+2w_l\partial_x+2(Bw)_l\partial_y+w_l,
 \qquad 1\le l\le n.
\end{aligned}\tag{6}
$$
多項式座標変換 $s=x-q_1(w),\ t=y-q_2(w),\ v=w$ は多項式逆写像を持ち、ヤコビアンは1である。新座標で u は $H_0(s),H_0(t)$ とガウス密度の外積になる。作用素はそれぞれ $s\partial_s,t\partial_t,\partial_{v_l}+v_l$ となり、$s\delta_0(s)=0$ とガウス密度の微分則から u を消す。これで二つの境界が交わる場所でも作用素の恒等式が従う。

微分次数によるフィルトレーションで、対応する主記号の共通零点集合は
$$
 s\sigma=t\tau=0,\qquad \nu_1=\dots=\nu_n=0
$$
である。ここで $(\sigma,\tau,\nu)$ は $(s,t,v)$ に双対な変数である。各積の零点集合は二本の直線の和で、全体の複素次元は $n+2$。元の座標でも余接変換により次元は等しい。$D_{n+2}/I$ の特性多様体はこの集合に含まれる。u が非零なので商は非零であり、Bernstein の不等式から次元はちょうど $n+2$ である。従って I はホロノミックである。

### 証明 5b　積分による閉性

射影 $\pi(x,y,w)=(x,y)$ は $\operatorname{supp}u$ 上で固有である。実際、任意の空でないコンパクト集合 $K\subset\mathbb R^2$ に対し、その逆像と台の共通部分は閉集合であり、
$$
 \|w\|^2\le x\le\max_{(a,b)\in K}a
$$
を満たすので有界である。従って閾値にコンパクト台を持つ試験関数を用いた部分積分で w の無限遠からの項はない。

[Oaku, Definition 4・Theorem 1（pp. 14–15）](https://arxiv.org/pdf/1108.4853#page=14) を $U=\mathbb R^2$ で適用する。積分イデアル
$$
 J=\left(I+\sum_{l=1}^{n}\partial_{w_l}D_{n+2}\right)\cap D_2
 \tag{7}
$$
はホロノミックで $J\subseteq\operatorname{Ann}_{D_2}(F)$ である。従って $D_2 F$ はホロノミック加群 $D_2/J$ の商としてホロノミックである。J と消去イデアルの等号は仮定しない。

$R_i$ は w の多項式なので $R_i u\in D_{n+2}u$ であり、この元の生成する部分加群もホロノミックである。台は広がらないので同じ積分定理が $G_i$ に適用できる。$T_i,S_i,M_i$ はその分布微分であり、各々の生成する加群は $D_2G_i$ の部分加群である。これで第1項を得る。

### 証明 5c　大域的なランク上界

開領域上の等式だけでは境界に集中した分布を見落とす可能性がある。そこで、まず分母を含まない関係を全平面上で導く。以下の微分はすべて分布微分とする。

$M_i$ は重み $R_i$ を付けた $(X,Y)$ の同時分布、$f=F_{xy}$ は同時分布そのものである。例えば試験関数 $\varphi$ に対し $\langle M_i,\varphi\rangle=E[R_i\varphi(X,Y)]$。従って
$$
 xF_x=\sum T_i,\quad yF_y=\sum\lambda_iS_i,\quad
 xf=\sum M_i,\quad yf=\sum\lambda_i M_i. \tag{8}
$$
最初の二式は、片方の閾値をデルタ分布で評価しもう一方を指示関数のまま残せば従う。定理1 の部分積分は試験関数の台を開領域内に制限しないので、$G_i=2a_iF-2T_i-2\lambda_iS_i$ とその微分、特に (3) は全平面で成立する。

さらに $E_0=x\partial_x+y\partial_y$ と置くと
$$
 E_0M_i=(A-1-x/2)M_i. \tag{9}
$$
実際、$\psi_s(r)=\varphi(r,rs)$ として L1 の方向分解を試験関数に用いると
$$
 \langle E_0M_i,\varphi\rangle
 =-\int g_i(s)\int_0^\infty rp(r)
 \big[r\psi_s'(r)+2\psi_s(r)\big]dr\,ds.
$$
$r^2p(r)=O(r^{A+1})$ は原点で消え、無限遠では試験関数が消える。r について部分積分すると $(r^2p(r))'-2rp(r)=(A-1-r/2)rp(r)$ となる。s については微分していない。したがって (9) は原点と全固有値境界を含めて成立する。(3) の x 倍から (9) を引けば
$$
 (\lambda_i x-y)\partial_y M_i=a_i\sum_l M_l-(A-1)M_i. \tag{10}
$$

ここで初めて係数体 $K=\mathbb C(x,y)$ に移る。全成分の生成する分布加群 $N=D_2F+\sum_i(D_2T_i+D_2S_i+D_2M_i)$ を $\mathbb C[x,y]$ 上で局所化する。(8) から $\sum_i(\lambda_i x-y)M_i=0$ なので $M_k$ を消去できる。(8)–(10)、(3) および T,S の部分積分関係から、残る $3k$ 成分の K 線形包は両微分で閉じる。従ってこの線形包は $K\otimes N$ に等しい。局所化は完全なので
$$
 \operatorname{rank}(D_2F)
 =\dim_K(K\otimes_{\mathbb C[x,y]}D_2F)
 \le\dim_K(K\otimes_{\mathbb C[x,y]}N)\le 3k.
$$
ここでの除算は加群の局所化であり、境界上の分布を特異関数で割る操作は用いていない。□

### 適用範囲と点検例

**系 5.** 第1項の F のホロノミック性だけなら、$q_1$ を任意の正定値二次形式、$q_2$ を任意の実対称二次形式に置き換えてよい。(6) の二つの閾値の微分係数をそれぞれ $\partial_{w_l}q_1,\partial_{w_l}q_2$ に置き換え、最後のガウス項 $+w_l$ はそのままにする。最小固有値 $c>0$ により $c\|w\|^2\le q_1(w)$ なので固有性も保たれる。可換性は不要である。この拡張から 定理1 の具体的な行列や第2項のランク上界は導いていない。

**境界の点検例.** $k=2,\ (n_1,n_2)=(2,2),\ (\lambda_1,\lambda_2)=(1,3)$ では変数変換から
$$
 f=\tfrac18 e^{-x/2} H_0(y-x)H_0(3x-y),\quad
 M_1=\tfrac{3x-y}{2} f,\qquad M_2=\tfrac{y-x}{2} f.
$$
(3) の左辺で、$\partial_x+\lambda_i\partial_y$ は一方の境界に接し、もう一方の境界のデルタ項にはゼロになる一次因子が掛かる。(9) の Euler 作用素は両方の境界に接する。従ってこの例でも境界の項を落とさず (3)、(9) を確認できる。

**別検算（ラプラス変換）.** 正の変換変数 $s,t$ について $b_i=1+2s+2\lambda_i t$ とおく。独立なカイ二乗変数の積分から
$$
 \widehat f=\prod b_i^{-a_i},\qquad
 \widehat M_i=2a_i\widehat f/b_i.
$$
全平面上の分布微分を変換するので $\partial_x,\partial_y$ は $s,t$ の乗算に、$x,y$ は $-\partial_s,-\partial_t$ に移る。(3) は $b_i\widehat M_i=2a_i\widehat f$、(9) は
$$
 -(2+s\partial_s+t\partial_t)\widehat M_i
 =(A-1)\widehat M_i+\tfrac12\partial_s\widehat M_i
$$
となり、上の積を微分して確認できる。重複度を含む4次元、3次元、7次元の例で (8) の M の二式、(3)、(9)、(10) の変換後の差を SymPy で簡約し、全てゼロとなった。

## 9. 放射方向の縮約と安定性

### 系 2　放射方向への制限と明示的輸送

$\lambda_j<z<\lambda_{j+1}$ を固定し、$x_0,x>0$ とする。定理 1 の系を半直線 $y=zx$ に制限すると、任意の解について
$$
 M_i(x,zx)=L(x,x_0)M_i(x_0,zx_0),\qquad
 L(x,x_0)=\left(\frac{x}{x_0}\right)^{A-1}e^{-(x-x_0)/2}.
$$
さらに、確率分布から定まる解では
$$
 T_i(x,zx)=\frac{x}{x_0}L(x,x_0)T_i(x_0,zx_0).
$$
従ってこの解では $M,T$ を明示式で与え、$S_1,\ldots,S_k,F$ のみを次の $k+1$ 本の方程式で輸送できる。ドットは半直線上の x 微分を表す。
$$
 \dot S_i=\left(1-\frac{z}{\lambda_i}\right)M_i
       +\frac{z}{\lambda_i}(a_i c-S_i/2),\qquad
 \dot F=b+zc.
$$

**証明.** 連鎖律より $\dot U=(P+zQ)U$。(2) の最終行で $-zM_{i,y}$ と $zM_{i,y}$ が相殺し、
$\dot M_i=((A-1)/x-1/2)M_i$ を得る。積分すると第一式が従う。消去した $M_k$ も固定した z の下では定係数の線形結合なので同じ式を満たす。確率解では (1) の $T_i$ に現れる方向積分が一定であり、$p(x)/p(x_0)=L(x,x_0)$ から第二式を得る。残る二式は (2) の各行を放射方向に合成すれば従う。□

**数値計算上の範囲.** 同じ半直線上では $M$ の初期誤差も厳密な輸送で L 倍される。L は 1 を超え得るため、全状態の数値安定性はこの系からは保証されない。高次元実験の radial と fine_radial は始点を終点と同じ比率に選び、元の $3k$ 成分を数値積分した。縮約系の比較実験では順方向で輸送時間が短縮した一方、逆方向で両方式に大きな誤差が生じた。

### 命題 1 放射方向の逆輸送における摂動の増幅

系 2 の半直線上で $M$ を共通に持つ二解の $S$ 成分の差を $u$ とする。
$\lambda=(\lambda_i)_i,\ a=(a_i)_i,\ v=(\sqrt{a_i})_i$ を列ベクトルとし、
$\Lambda=\operatorname{diag}(\lambda_i),\ R=\operatorname{diag}(\lambda_i/\sqrt{a_i})$ と置く。
逆向きの距離を $t=x_0-x$、$0\le t<x_0$ とし、
$u(x_0-t)=\Phi(t)u(x_0)$、$\Phi(0)=I_k$ で伝播行列を定める。

**(i) 対称化.** $w(t)=Ru(x_0-t)$ の方程式は
$$
 \frac{dw}{dt}=C(t)w,\qquad
 C(t)=\frac z2\Lambda^{-1}-\frac{vv^T}{x_0-t}.
$$

**(ii) 増幅の上下界.** $\gamma=z/(2\lambda_1)$ と置くと
$$
 \|w(t)\|_2\le e^{\gamma t}\|w(0)\|_2.
$$
元の座標では、$\kappa_2(R)=\|R\|_2\|R^{-1}\|_2$ として
$$
 \left[\left(\frac{x_0-t}{x_0}\right)^A
 \exp\left(\frac{zt}{2}\sum_{i=1}^k\lambda_i^{-1}\right)\right]^{1/k}
 \le \sigma_{\max}(\Phi(t))\le \kappa_2(R)e^{\gamma t}.
$$

**証明.** 系 2 で $c=\lambda^TS/(zx)$ を代入し、二解の差を取ると
$$
 \frac{du}{dx}=\left(\frac{\Lambda^{-1}a\lambda^T}{x}
                 -\frac z2\Lambda^{-1}\right)u.
$$
$R\Lambda^{-1}a=v$、$\lambda^TR^{-1}=v^T$ と $dx/dt=-1$ から (i) が従う。
$C(t)$ は対称であり、
$$
 \frac12\frac{d}{dt}\|w\|_2^2
 =\frac z2\sum_i\frac{w_i^2}{\lambda_i}
  -\frac{(v^Tw)^2}{x_0-t}\le\gamma\|w\|_2^2.
$$
積分すると重み付きノルムの上界を得る。$w$ の伝播行列は $R\Phi R^{-1}$ なので、元の座標の上界も従う。
一方、$v^Tv=A$ であり、Liouville の公式から
$$
 \log\det\Phi(t)=\int_0^t\operatorname{tr}C(s)\,ds
 =\frac{zt}{2}\sum_i\lambda_i^{-1}+A\log\frac{x_0-t}{x_0}.
$$
特異値の積は $|\det\Phi|$ であり、その幾何平均は最大特異値以下である。□

**再初期化の判断基準.** $0<\varepsilon\le\tau$ とし、$\|w(0)\|_2\le\varepsilon$ が既知なら、
$$
 t\le t_{\mathrm{safe}}=\frac{2\lambda_1}{z}\log\frac{\tau}{\varepsilon}
$$
は斉次摂動を全区間で $\tau$ 以下に保つ十分条件である。これを超える逆輸送では目的点で再初期化するのが保守的な選択となる。下界は最も増幅される方向についての評価で、個々の摂動が必ず増幅されるとは限らない。

$M$ のずれや積分残差を含めて $dw/dt=C(t)w+r(t)$ と書ける場合、任意の部分区間で同じ上界が成り立つため、定数変化法より
$$
 \|w(t)\|_2\le e^{\gamma t}\varepsilon+
 \int_0^t e^{\gamma(t-s)}\|r(s)\|_2\,ds.
$$
この場合は右辺全体を許容幅と比較する。残差の上界が未知の場合、斉次項の判定だけでは数値解の精度を保証できない。いずれも $S$ に対する評価であり、$F$ の絶対誤差には別途 $\dot F=b+zc$ を通じた評価が必要である。逆輸送実験ではこの区別を初期値と積分誤差の分離により調べた。

## 10. 数値実験

**表1　単点 CDF の精度達成数。** 各次元で全固有値が異なる50例と重複を含む50例を生成した。固有値は [0.5,5] の対数一様分布から採り、x はカイ二乗分布の10〜90パーセンタイルの範囲、z は幅に比例して選んだ固有値区間の内部とした。参照値との絶対差 1e-10 以下を数えた。固定格子反転、適応反転、目的点初期化、全系と縮約系による固定比輸送の順に示す。

| n | Fixed | Adaptive | Direct | Full | Reduced |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 25 | 100 | 100 | 100 |
| 7 | 34 | 70 | 99 | 99 | 99 |
| 20 | 94 | 97 | 100 | 100 | 100 |
| 50 | 100 | 100 | 100 | 100 | 100 |

直接初期化と輸送は初回測定、適応反転は追加測定である。輸送は両閾値を0.9倍した点から開始した。7次元の1例は共通参照の不確かさから集計上保留とした。適応反転の292例のうち刻みと範囲の変更差がともに 1e-11 以下だったのは209例で、残り83例は探索上限の値が参照と一致した。

**参照値の密度式。** 検算の一つに $V_s=(X/2)(D-s)$ の原点での密度を用いた。$A=n/2>1$ かつ全ての i で $s\ne\lambda_i$ のとき、X と D の独立性と $E[2/X]=1/(A-1)$ から $g(s)=(A-1)f_{V_s}(0)$ を得る。有限個の節点を除いても補題1の積分値は変わらない。$A>1$ はこの密度による検算の条件である。定理3の重み付き反転は節点を避ければ $A=1$ でも使える。

**表2　単点評価の計算時間。** 絶対差の目標を $10^{-10}$ として再測定した。反転公式 [1] に対する独自の格子探索を改め、各候補で刻み半減と範囲倍増を個別に試し、両方の変化量が $10^{-11}$ 以下なら停止した。400例中291例が参照値と一致し、うち263例は停止条件も満たした。ほかに停止した1例は参照値の不確かさから保留とした。変化量による判定は厳密な誤差保証を与えない。

| n | 縮約勝数 / 共通合格 | 倍率中央値 | 再検査時の勝数 / 共通合格 | 再検査倍率 |
|---:|---:|---:|---:|---:|
| 3 | 24/24 | 338 | 10/10 | 53.5 |
| 7 | 70/70 | 109 | 58/58 | 22 |
| 20 | 43/97 | 0.948 | 3/94 | 0.181 |
| 50 | 0/100 | 0.104 | — | — |

倍率は同じ入力での反転時間を縮約 HGM の時間で割った値である。通常比較では両方式が参照値と一致した例を対象とし、反転には探索、縮約には初期化と輸送の費用を含めた。再検査時は両方式に変化量の条件も課し、縮約は初期化の次数を倍、刻みを半分にした再計算を時間に含めた。ODE の許容差は共通である。50次元は通常計算と高精度計算に独立の3秒枠を設けて別途測定した。高精度計算は60例で時間を超過したため、合算での比較を省いた。

目的点での直接初期化は、手前で初期化して輸送する方法より3次元で100例中94例、7次元で99例中93例速かった。今回の格子探索に対する速度差を輸送自体の効果とは解釈できない。各方式は1スレッドで予熱後7回計測した。先頭50例の後は入力間を4並列としたため、負荷の変動が時間と超過判定に影響し得る。

**境界横断。** 固有値 (1,3,4,7)、重複度 (1,2,1,3)、x=4 とし、z を2から5.5まで昇順に動かした。等間隔1万点に境界2点を追加した。初期化を含む7反復の中央値を独立に3組求め、その中央値を比較した。Apple M4 で接続と補助求積の併用は60.78 ms、区分的 Chebyshev 補間は3.41 ms だった。両方向と近傍追加点を含む最大絶対差はそれぞれ 5.25e-12、4.59e-11 であった。

**安定性。** 固有値1から50、各重複度2、z=25.75 の例で、x を100の前後1標準偏差の間で動かした。縮約系の21点の最大絶対差は順方向で 2.19e-15、逆方向では 1.72e139 に達した。各方向の始点で別々に初期化した。

## 11. 形式検証

**表3　Lean による検証範囲。** 宣言名は共通の接頭辞 `HGM.` を省いた。各証明の仮定は宣言に記載している。

| 対象 | 主な宣言 | 検証範囲 |
|---|---|---|
| 補題1・定理1 | `Normal.Spectral.matrixCDF_eq`、`Normal.normal_reduced`、`Normal.analytic_U` | 正規モデルと各開領域での微分系・解析性 |
| 定理2 | `flatness`、`Transport.Formal.curvature_zero`、`Transport.Path.path_independent` | 有理式の恒等式と同一領域内の経路独立性 |
| 定理3・系3 | `Fourier.theorem3`、`Fourier.initialState_restore`、`Fourier.corollary3` | 節点を避けた反転・初期値復元・切り捨て評価 |
| 定理4・系4 | `Connection.Crossing.fourier_connection`、`Connection.Frobenius.freedom`、`Connection.Stability.corollary4` | 内部境界の接続・自由度・安定性 |
| 定理5・系5 | `T5.DimensionBridge.theorem5_one_via_oaku`、`T5.DimensionBridge.corollary5_via_oaku`、`T5.CyclicBridge.rank_bound` | 大域ホロノミーと対象モデルのランク上界 |
| 系1・系2 | `Transport.FiniteSpan.normal_bound`、`Transport.reduction` | 高階偏導関数の張る空間と放射方向の縮約 |
| 命題1 | `P1.propagator_bound`、`P1.IsPropagator.lower_le_sigmaMax`、`P1.safe_interval` | 初期 M が一致する場合の摂動評価 |

3次元で y を固定した系 `Examples.Three.system_lower` と `Examples.Three.system_upper` では、二つの開領域で CDF と完全楕円積分の微分公式を導出した。`Reference.BivariateInversion.model_cdf` は Dirichlet 積分の極限を含めて証明した。別途行った密度による検算は `Reference.DirectionReference.zero_density` と `Reference.DirectionReference.density_formula` に対応する。検証対象は厳密な恒等式と評価式であり、浮動小数点実装、経験的な停止規則、計測値は含まない。

## 12. 考察と限界

単点では目的点の初期化だけで確率が得られ、輸送追加の一般的な速度上の利点は認められなかった。境界が既知なら直接法も区間分割や端点変換を利用できる。平坦性が保証するのは厳密解の経路独立性であり、丸め誤差は経路によって増幅し得る。ランクの最小性、一般の非可換対の明示的な系、計算全体の誤差保証は未解決である。

## 13. 結論

二つの閾値を動かすための有限次元系を導出し、内部境界での接続に必要な補助情報を示した。実用上は輸送方向と初期化費用を考慮し、直接評価との比較が必要である。

## 参考文献

1. N. G. Shephard. [Numerical Integration Rules for Multivariate Inversions](https://shephard.scholars.harvard.edu/sites/g/files/omnuum7741/files/numer91.pdf), §4.
2. T. Koyama and A. Takemura. [Holonomic gradient method for distribution function of a weighted sum of noncentral chi-square random variables](https://arxiv.org/abs/1503.00378).
3. E. Neuman and P. J. Van Fleet. [Moments of Dirichlet Splines and Their Applications to Hypergeometric Functions](https://arxiv.org/abs/math/9310222), Theorem 3.1.
4. C. F. Dunkl et al. [Real numerical shadow and generalized B-splines](https://arxiv.org/abs/1409.4941).
5. J. P. Imhof. [Computing the distribution of quadratic forms in normal variables](https://doi.org/10.1093/biomet/48.3-4.419), §3.
6. T. Oaku. [Algorithms for integrals of holonomic functions over domains defined by polynomial inequalities](https://arxiv.org/abs/1108.4853), Theorem 1.
