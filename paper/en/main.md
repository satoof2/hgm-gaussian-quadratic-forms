# Holonomic Gradient Method for the Joint Distribution of Gaussian Quadratic Forms

satoof2

**Abstract.** When two tests use the same sample and either can trigger rejection, calibrating the overall significance level requires the probability that both statistics lie at or below their critical values. In the centered Gaussian case, we give a natural extension of the holonomic gradient method of Koyama and Takemura (2016) from one threshold to two. We evaluate the joint distribution function of the squared norm and a positive definite quadratic form of the same standard Gaussian vector as both thresholds vary. We construct a rational differential system with three state variables per distinct eigenvalue of the second form and prove complete integrability after eliminating a linear constraint. At an interior singular boundary, continuity leaves a local degree of freedom. Weighted direction densities supply the missing data. Numerical experiments separate initialization and transport costs and examine how the direction of transport affects error amplification.

## 1. Introduction

Suppose we apply two tests to the same sample, each at the 5% significance level. Under the null hypothesis, how often will at least one test reject? If the tests always reject together, the answer is 5%. If they are independent, it is $1-0.95^2=0.0975$, or 9.75%. For tests based on the same sample, we need to account for the dependence between the statistics.

For example, let a standardized vector of sample means $Z$ have distribution $N_n(0,I_n)$ under the null. The statistic $X=Z^\top Z$ gives equal weight to deviations in all directions. A second statistic $Y=Z^\top BZ$, with $B$ symmetric positive definite, can give more weight to selected directions. With critical values $x,y$, the overall probability of a Type I error is
$$
\Pr(X>x\ \text{or}\ Y>y)=1-F(x,y),\qquad F(x,y)=\Pr(X\le x,\ Y\le y).
$$
Both statistics use the same $Z$, so multiplying their marginal CDFs generally gives the wrong value of $F$.

**Calibrating the critical values.** Take $n=4$ and $B=\operatorname{diag}(1,1,3,3)$. The sums of squares of the first and last pairs of coordinates, $R_1,R_2$, are independent chi-square variables with two degrees of freedom each. Then $X=R_1+R_2$ and $Y=R_1+3R_2$. Setting each upper-tail probability to 5% gives an overall rejection probability of about 6.94%. To obtain an overall level of 5% with equal marginal tails, we instead set each tail probability to about 3.54%. Conditioning on $R_2$ gives a one-dimensional integral for checking these values.

Calibration requires repeated evaluations of $F$ at different thresholds for the same matrix $B$. The holonomic gradient method starts with the probability and auxiliary quantities at one point and solves differential equations in the thresholds to obtain their values at the next point. Which quantities suffice to continue the calculation? How can we cross a boundary where the coefficients become singular?

Theorem 1 specifies the state and its derivatives in both thresholds. Theorem 2 establishes path independence of exact transport within a sector. Theorem 4 identifies the extra data needed to cross an interior boundary. These are the three main results. Theorem 3 constructs initial values and Theorem 5 gives a global distributional statement.

## 2. Related work

Shephard [1] inverts the joint characteristic function of two Gaussian quadratic forms. Koyama and Takemura [2] use radial transport to compute the distribution function of a weighted sum of independent noncentral chi-square variables. Their central case includes the marginal distribution of $Y$. Since $Y\ge\lambda_{\min}(B)X$, we recover this one-threshold problem whenever $y\le\lambda_{\min}(B)x$, where $F(x,y)=\Pr(Y\le y)$. For $\lambda_{\min}(B)x<y<\lambda_{\max}(B)x$, both constraints matter. We extend the method to transport the joint probability in both thresholds.

We use the Dirichlet spline representation [3,4]. In fact, substituting the shifted parameter $a+e_i$ into [3, Theorem 3.1] and integrating by parts gives (4). Differentiating the scalar inversion formula [5] with respect to a knot also yields (5). The contribution here lies in coupling the direction equations to threshold derivatives and specifying data for transport between sectors.

## 3. Model and direction decomposition

Let $Z\sim N_n(0,I_n)$, $X=Z^TZ$ and $Y=Z^TBZ$ with real symmetric positive definite $B$. Its distinct eigenvalues are $0<\lambda_1<\cdots<\lambda_k$, with multiplicities $n_i$ and $k\ge2$. In an orthogonal eigenbasis the independent group sums of squares $R_i$ have chi-square laws with $n_i$ degrees of freedom. Thus $X=\sum R_i$ and $Y=\sum\lambda_iR_i$. Put $a_i=n_i/2$, $A=n/2$, and denote the density and CDF of X by $p,P_n$. Write $z=y/x$ and $\Omega_j=\{x>0,\lambda_j<z<\lambda_{j+1}\}$.

Let $H=1_{X\le x}1_{Y\le y}$, $F=E[H]$, $G_i=E[R_iH]$, and $(T_i,S_i,M_i)=(G_{i,x},G_{i,y},G_{i,xy})$.

**Lemma 1.** With $W_i=R_i/X$, the vector W has Dirichlet parameters a and is independent of X. Indeed, the change $R_i=rw_i$ has Jacobian $r^{k-1}$ and the joint density factors. The nonconstant affine projection $D=Y/X=\sum\lambda_iW_i$ has a density g. Define $g_i(s)ds=E[W_i1_{D\in ds}]$. Then $g=\sum g_i$ and $sg=\sum\lambda_i g_i$. Changing variables from $(r,s)$ to $(r,rs)$ gives
$$
 f=F_{xy}=p(x)g(z)/x,\qquad M_i=p(x)g_i(z).
$$
For $r_s=\min(x,y/s)$, conditioning yields
$$
 F=\int_{\lambda_1}^{\lambda_k}P_n(r_s)g(s)\,ds,\qquad
 G_i=\int_{\lambda_1}^{\lambda_k} g_i(s)\int_0^{r_s} r p(r)\,dr\,ds.
$$
On compact subsets of the positive quadrant the first difference quotients of the inner primitives are uniformly bounded, and the switching point has zero mass. Dominated convergence gives continuity of the first derivatives and
$$
 T_i=xp(x)\int_{s<z}g_i(s)\,ds,\qquad
 S_i=\int_{s>z}\frac{y}{s^2}p(y/s)g_i(s)\,ds. \tag{1}
$$

## 4. Rational closure

**Theorem 1.** In each open sector the real analytic state $U=(F,T_1,\ldots,T_k,S_1,\ldots,S_k,M_1,\ldots,M_{k-1})^T$ satisfies $U_x=PU$, $U_y=QU$. Here $M_k,b,c,f$ are linear forms in the state and $h$ is independent of the state. Set
$$
 M_k=\frac{\sum_{i<k}(z-\lambda_i)M_i}{\lambda_k-z},\quad
 b=\frac{\sum_i T_i}{x},\quad c=\frac{\sum_i\lambda_i S_i}{y},\quad
 f=\frac{\sum_iM_i}{x},\quad h=\frac{A-1}{x}.
$$
The system reads
$$
\begin{aligned}
 F_x&=b,& F_y&=c,\\
 T_{i,x}&=a_i b-T_i/2-\lambda_iM_i,&T_{i,y}&=M_i,\\
 S_{i,x}&=M_i,& S_{i,y}&=(a_i c-S_i/2-M_i)/\lambda_i,\\
 M_{i,x}&=(h-1/2)M_i-zM_{i,y},&
 M_{i,y}&=(a_i f-hM_i)/(\lambda_i-z).
\end{aligned}\tag{2}
$$
Use the last row for $i<k$ after elimination.

**Proof.** Evaluating the weights on each threshold gives $xF_x=\sum T_i$ and $yF_y=\sum\lambda_i S_i$. Lemma 1 supplies both identities for the mixed derivatives and hence the elimination formula. The density $q_i$ of $R_i$ satisfies $(rq_i)'=(a_i-r/2)q_i$. Pair H with a compactly supported smooth test function in the thresholds. Integration by parts in $R_i$ has no endpoint contributions since $rq_i$ vanishes at zero and decays exponentially. Applying $\partial_{R_i}H=-(\partial_x+\lambda_i\partial_y)H$ yields
$$
 G_i=2a_iF-2T_i-2\lambda_iS_i.
$$
Its first and mixed distributional derivatives give the middle rows of (2) and
$$
 M_{i,x}+\lambda_i M_{i,y}=a_i f-M_i/2 \tag{3}
$$
At fixed z, $M_i=p(x)g_i(z)$ has logarithmic radial factor $p'/p=h-1/2$. Subtracting this radial equation from (3) gives the last row of (2). Dividing out p leaves
$$
 g_i'(z)=\frac{a_i\sum_l g_l(z)-(A-1)g_i(z)}{\lambda_i-z}. \tag{4}
$$
The right side is locally integrable in a sector, so the weak solution has a locally absolutely continuous representative. Analytic ODE coefficients then give analytic direction densities. The continuous F,T,S have continuous distributional first derivatives by (2). Solving the analytic equations locally along successive coordinate segments yields analyticity of U. □

**Corollary 1.** By the product rule every derivative of F lies in the rational span of U. Each sector germ is D-finite of rank at most $3k$.

## 5. Complete integrability

**Theorem 2.** The reduced system satisfies the rational matrix identity
$$
 P_y-Q_x+PQ-QP=0
$$
Transport of any initial state inside one sector is path independent.

**Proof.** Restore the last M component. With C the matrix in (4),
$$
 \partial_x|_z M=(h-1/2)I M,\qquad \partial_z|_x M=C(z)M.
$$
The scalar radial matrix commutes with C and the two depend on separate variables. The constraint $L=\sum_i(\lambda_i-z)M_i$ obeys
$$
 \partial_z L=-\sum M_i+\sum_i(a_i\sum_l M_l-(A-1)M_i)=0,
 \qquad \partial_x|_z L=(h-1/2)L.
$$
Hence the chart given by the first $k-1$ coordinates on $L=0$ preserves commutation. For formal total derivatives along the system, $D_y b=D_x c=f$ proves the F row. Equation (3) gives
$$
\begin{aligned}
 D_yD_xT_i&=a_i f-M_i/2-\lambda_iD_y M_i=D_x M_i=D_xD_yT_i,\\
 D_xD_yS_i&=(a_i f-M_i/2-D_xM_i)/\lambda_i=D_yM_i=D_yD_xS_i.
\end{aligned}
$$
This proves the identity for arbitrary states. The sector is convex, so flatness gives path independence. □

## 6. Weighted Fourier initialization

**Theorem 3.** Fix $\lambda_1<s<\lambda_k$ away from the knots. Set $L_0=\lambda_k-\lambda_1$, $d_l=(s-\lambda_l)/L_0$, $b_l(t)=1+itd_l$. With principal powers,
$$
 g_i(s)=\frac{a_i}{\pi L_0}\int_0^\infty
 \operatorname{Re}\left[b_i(t)^{-1}\prod_l b_l(t)^{-a_l}\right]dt. \tag{5}
$$
The integral converges absolutely. Equations (1) and Lemma 1 recover the initial state.

**Proof.** The variables $V_i=R_i/2$ are independent unit-scale gamma variables. Their sum $B_0$ is independent of W. Define the finite measure
$$
 \mu_{i,s}(E)=E[V_i1_{\{B_0(s-D)/L_0\in E\}}]
$$
Its negative-sign Fourier transform is $a_i b_i^{-1}\prod b_l^{-a_l}$ by gamma integration. It decays as $O(|t|^{-A-1})$. Inversion gives a continuous density at zero. Conditioning on the sum and extending the direction densities by zero gives
$$
 \frac{\mu_{i,s}([-\epsilon,\epsilon])}{2\epsilon}
 = L_0 E\left[\frac{1}{2\eta}\int_{s-\eta}^{s+\eta}g_i(v)\,dv\right],
 \qquad \eta=\frac{L_0\epsilon}{B_0}.
$$
For small averaging radii use local continuity and for larger ones use the total mass divided by twice a fixed positive radius. Dominated convergence identifies the limit with $L_0g_i(s)$. No value at a knot is needed. □

**Corollary 3.** Restriction to $[\epsilon,T]$ incurs an absolute truncation error at most
$$
 \frac{a_i}{\pi L_0}\left(\epsilon+
 \frac{T^{-A}}{A|d_i|}\prod_l|d_l|^{-a_l}\right)
$$
by $|b_l|\ge\max(1,t|d_l|)$. This pointwise estimate deteriorates near knots and excludes discretization.

## 7. Interior singular boundaries

**Theorem 4.** Fix x positive and $u=y/x-\lambda_j$ for $1<j<k$. The unreduced M equation has a rank-one residue with exponents zero and $\rho=A-a_j-1\ge0$. All one-sided solutions are locally integrable. Given M on both sides, F,T,S have a unique absolutely continuous continuation from one side. The fixed-x equations, the constraint and continuity of F,T,S alone leave a free parameter. For positive $\rho$, imposing continuity of M still leaves this freedom whenever a continuous connection exists.

**Proof.** Using (4) with the all-ones vector gives
$$
 \frac{dM}{du}=\left(\frac{R}{u}+B_1(u)\right)M,\qquad
 R=e_j\big((A-1)e_j^T-a_j\mathbf1^T\big).
$$
Here $B_1$ is analytic, $R^2=\rho R$, and there is at least one coordinate on either side. At zero exponent collision R is nonzero and nilpotent. Write $t=|u|$ and absorb the sign into the analytic coefficients. Substitution of $t^p\sum v_m t^m$ gives
$$
 ((p+m)I-R)v_m=\sum_{l=0}^{m-1} B_l v_{m-1-l},
$$
For $p=\rho$, $v_0=e_j$, all positive steps are invertible, giving $V=t^\rho(e_j+O(t))$. For positive $\rho$ use a basis of the kernel for exponent zero. Only a positive integral $m=\rho$ can obstruct the recurrence. Adding a multiple of $V\log t$ removes the obstruction along $e_j$. When $\rho=0$ supplement the kernel by w with $Rw=e_j$ and add $V\log t$. For any radius r inside the analytic disk, the scaled coefficient norms $r^m\|v_m\|$ are bounded by $O(1/m)$ times their previous maximum plus a bounded correction from V, since $\sum\|B_l\|r^l$ converges. This proves convergence and at worst logarithmic growth.

Put $W_*=(F,T,S)^T$. At fixed x,
$$
 \frac{dW_*}{du}=C_0(u)W_*+D_0M(u)
$$
The blocks of the right side are $xc,xM_i,x(a_i c-S_i/2-M_i)/\lambda_i$. Thus $C_0$ is continuous through the ray. For a fundamental matrix of the homogeneous equation,
$$
 W_*(u)=\Phi(u)\left[\Phi(u_0)^{-1}W_*(u_0)+
 \int_{u_0}^u\Phi(v)^{-1}D_0M(v)\,dv\right].
$$
This gives existence and uniqueness with the specified forcing. A point value of M on the ray plays no role.

On the outgoing side add any multiple of V to M. Its constraint is constant and tends to zero since all components other than j vanish in the limit and the j coefficient vanishes. Solve the difference equation for $W_*$ with zero boundary data. Continuity is preserved, even for M when $\rho>0$. This freedom concerns local solutions only. The probability law fixes the forcing. □

**Corollary 4.** On an interval of length $\ell$, let $K=\sup\|C_0\|$. Grönwall's inequality gives
$$
 \|\Delta W_*\|_\infty\le e^{K\ell}
 \left(\|\Delta W_*(u_0)\|+\|D_0\|\,\|\Delta M\|_{L^1}\right)
$$

## 8. Global holonomicity

**Theorem 5.** On the full threshold plane F and all weighted components are holonomic distributions. With $D_2$ the complex Weyl algebra in x,y, the rank of $D_2F$ is at most $3k$.

**Proof.** Let $q_1(w)=w^Tw$, $q_2(w)=w^TBw$ and let $H_0$ denote the Heaviside function. Integrate the following distribution over w:
$$
 u(x,y,w)=(2\pi)^{-n/2}e^{-q_1(w)/2}
 H_0(x-q_1(w))H_0(y-q_2(w))
$$
The left ideal I generated by the following operators annihilates it:
$$
\begin{aligned}
 L_x&=(x-q_1)\partial_x,\qquad L_y=(y-q_2)\partial_y,\\
 L_l&=\partial_{w_l}+2w_l\partial_x+2(Bw)_l\partial_y+w_l,
 \qquad 1\le l\le n.
\end{aligned}\tag{6}
$$
In the polynomial coordinates $s=x-q_1,t=y-q_2,v=w$, the distribution is an exterior product and the operators become $s\partial_s,t\partial_t,\partial_{v_l}+v_l$. Their principal symbols vanish together on
$$
 s\sigma=t\tau=0,\qquad \nu_1=\dots=\nu_n=0
$$
This variety has dimension $n+2$. The quotient is nonzero, so Bernstein's inequality gives holonomicity. The support projects properly onto the threshold plane since over compact K,
$$
 \|w\|^2\le x\le\max_{(a,b)\in K}a
$$
Oaku's integration theorem [6] yields a holonomic ideal annihilating F,
$$
 J=\left(I+\sum_{l=1}^{n}\partial_{w_l}D_{n+2}\right)\cap D_2
 \tag{7}
$$
The cyclic module is a quotient. Polynomial weighting produces holonomic submodules without enlarging support, and integration followed by differentiation gives the other assertions of holonomicity.

For the rank, first retain boundary distributions. Testing the weighted measures on thresholds gives
$$
 xF_x=\sum T_i,\quad yF_y=\sum\lambda_iS_i,\quad
 xf=\sum M_i,\quad yf=\sum\lambda_i M_i. \tag{8}
$$
Equation (3) holds globally by the same integration by parts. With $E_0=x\partial_x+y\partial_y$,
$$
 E_0M_i=(A-1-x/2)M_i. \tag{9}
$$
Indeed, with $\psi_s(r)=\varphi(r,rs)$,
$$
 \langle E_0M_i,\varphi\rangle
 =-\int g_i(s)\int_0^\infty rp(r)
 \big[r\psi_s'(r)+2\psi_s(r)\big]dr\,ds.
$$
Integrating by parts gives (9), since $r^2p(r)$ vanishes at zero. Subtract (9) from x times (3) to obtain
$$
 (\lambda_i x-y)\partial_y M_i=a_i\sum_l M_l-(A-1)M_i. \tag{10}
$$
Localize $N=D_2F+\sum_i(D_2T_i+D_2S_i+D_2M_i)$ over $K=\mathbb C(x,y)$. Equations (8)–(10) eliminate the last M and close the remaining span under both derivatives. Exactness of localization gives
$$
 \operatorname{rank}(D_2F)
 =\dim_K(K\otimes_{\mathbb C[x,y]}D_2F)
 \le\dim_K(K\otimes_{\mathbb C[x,y]}N)\le 3k.
$$
This operation takes place in a module, avoiding division of distributions on their singular supports. □

**Corollary 5.** Holonomicity alone extends to positive definite first and arbitrary symmetric second forms. Replace the threshold coefficients in (6) by the corresponding gradients. Positive definiteness preserves properness.

**Checks.** For multiplicities (2,2) and eigenvalues (1,3),
$$
 f=\tfrac18 e^{-x/2} H_0(y-x)H_0(3x-y),\quad
 M_1=\tfrac{3x-y}{2} f,\qquad M_2=\tfrac{y-x}{2} f.
$$
The directional derivative in (3) is tangent to one edge while the weight kills the delta term on the other. The Euler field is tangent to both. With positive Laplace variables and $b_i=1+2s+2\lambda_i t$,
$$
 \widehat f=\prod b_i^{-a_i},\qquad
 \widehat M_i=2a_i\widehat f/b_i.
$$
The transformed (3) follows immediately and (9) becomes
$$
 -(2+s\partial_s+t\partial_t)\widehat M_i
 =(A-1)\widehat M_i+\tfrac12\partial_s\widehat M_i
$$
which follows by differentiating the product.

## 9. Radial reduction and stability

**Corollary 2.** At fixed z, adding z times the last y derivative to the x derivative in (2) cancels the angular term. Thus for any solution
$$
 M_i(x,zx)=L(x,x_0)M_i(x_0,zx_0),\qquad
 L(x,x_0)=\left(\frac{x}{x_0}\right)^{A-1}e^{-(x-x_0)/2}.
$$
For the probability solution (1) also gives
$$
 T_i(x,zx)=\frac{x}{x_0}L(x,x_0)T_i(x_0,zx_0).
$$
The remaining $k+1$ equations, with dots denoting derivatives along the ray, are
$$
 \dot S_i=\left(1-\frac{z}{\lambda_i}\right)M_i
       +\frac{z}{\lambda_i}(a_i c-S_i/2),\qquad
 \dot F=b+zc.
$$

**Proposition 1.** For two solutions with the same M, let u be the difference of their S vectors. Write $\Lambda=\operatorname{diag}(\lambda_i)$, $R=\operatorname{diag}(\lambda_i/\sqrt{a_i})$, $v_i=\sqrt{a_i}$, and $w(t)=Ru(x_0-t)$ for $0\le t<x_0$. Then
$$
 \frac{dw}{dt}=C(t)w,\qquad
 C(t)=\frac z2\Lambda^{-1}-\frac{vv^T}{x_0-t}.
$$
With $\gamma=z/(2\lambda_1)$ and $u(x_0-t)=\Phi(t)u(x_0)$,
$$
 \|w(t)\|_2\le e^{\gamma t}\|w(0)\|_2.
$$
$$
 \left[\left(\frac{x_0-t}{x_0}\right)^A
 \exp\left(\frac{zt}{2}\sum_{i=1}^k\lambda_i^{-1}\right)\right]^{1/k}
 \le \sigma_{\max}(\Phi(t))\le \kappa_2(R)e^{\gamma t}.
$$

**Proof.** Subtraction gives
$$
 \frac{du}{dx}=\left(\frac{\Lambda^{-1}a\lambda^T}{x}
                 -\frac z2\Lambda^{-1}\right)u.
$$
Conjugation by R and reversal of time give the symmetric matrix above. The energy inequality
$$
 \frac12\frac{d}{dt}\|w\|_2^2
 =\frac z2\sum_i\frac{w_i^2}{\lambda_i}
  -\frac{(v^Tw)^2}{x_0-t}\le\gamma\|w\|_2^2.
$$
gives the upper bounds by integration and a change of norm. Liouville's formula gives
$$
 \log\det\Phi(t)=\int_0^t\operatorname{tr}C(s)\,ds
 =\frac{zt}{2}\sum_i\lambda_i^{-1}+A\log\frac{x_0-t}{x_0}.
$$
The largest singular value dominates the geometric mean. □

Given initial weighted error at most $0<\varepsilon\le\tau$, a sufficient condition for homogeneous error at most $\tau$ is
$$
 t\le t_{\mathrm{safe}}=\frac{2\lambda_1}{z}\log\frac{\tau}{\varepsilon}
$$
With additional forcing r in the w equation, variation of constants gives
$$
 \|w(t)\|_2\le e^{\gamma t}\varepsilon+
 \int_0^t e^{\gamma(t-s)}\|r(s)\|_2\,ds.
$$
This estimate alone does not bound numerical CDF error.

## 10. Numerical experiments

**Table 1. Single-query accuracy.** Each dimension includes 50 distinct and 50 repeated spectra. Eigenvalues were log-uniform on [0.5,5]. We sampled x between chi-square quantiles 0.1 and 0.9 and z inside a gap sampled in proportion to width. Counts give absolute differences at most 1e-10 from the reference for fixed-grid inversion, adaptive inversion, target initialization and two radial transports.

| n | Fixed | Adaptive | Direct | Full | Reduced |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 25 | 100 | 100 | 100 |
| 7 | 34 | 70 | 99 | 99 | 99 |
| 20 | 94 | 97 | 100 | 100 | 100 |
| 50 | 100 | 100 | 100 | 100 | 100 |

Initialization and transport use the original run. Adaptive inversion uses a separate run. Both transports start at 0.9 times the target thresholds. One seven-dimensional input was held out of the success counts for reference uncertainty. Only 209 of the 292 adaptive successes met both change tests at 1e-11. The other 83 agreed with the reference at the search limit.

**Reference densities.** One cross-check uses the density of $V_s=(X/2)(D-s)$ at zero. For $A=n/2>1$ and $s\ne\lambda_i$ for every i, independence of X and D gives $g(s)=(A-1)f_{V_s}(0)$, since $E[2/X]=1/(A-1)$. The finitely many knots do not change the integral in Lemma 1. The restriction $A>1$ applies to this density check. The weighted inversion in Theorem 3 also covers $A=1$ away from the knots.

**Table 2. Single-query timings.** We repeated the comparison at absolute tolerance $10^{-10}$. Our revised grid search for the inversion in [1] tests half the step and twice the range separately at each candidate. Both changes must be at most $10^{-11}$ for the search to stop. Of 400 inputs, 291 agreed with the reference, including 263 that also met the stopping rule. One further stop was withheld for reference uncertainty. A change test provides no rigorous error bound.

| n | Reduced wins / pairs | Median ratio | Checked wins / pairs | Checked ratio |
|---:|---:|---:|---:|---:|
| 3 | 24/24 | 338 | 10/10 | 53.5 |
| 7 | 70/70 | 109 | 58/58 | 22 |
| 20 | 43/97 | 0.948 | 3/94 | 0.181 |
| 50 | 0/100 | 0.104 | — | — |

Each ratio divides inversion time by reduced HGM time on the same input. The first comparison requires reference agreement by both methods. It charges inversion for the search and HGM for initialization and transport. The checked comparison additionally requires both change tests and charges HGM for a second run with twice the initialization order and half the step. The ODE tolerances are unchanged. In dimension 50 we used a separate run with independent three-second budgets for the standard and refined calculations. The refined run timed out in 60 cases, so we omit the combined comparison there.

At the target, direct initialization was faster than initialization followed by transport in 94 of 100 pairs in dimension 3 and 93 of 99 in dimension 7. The speed advantage over this grid search therefore does not establish a benefit from transport itself. Each method used one thread and seven timed runs after warm-up. After 50 serial inputs, four inputs ran concurrently, which may affect timings and timeouts.

**Crossing.** For eigenvalues (1,3,4,7), multiplicities (1,2,1,3) and x=4, we increased z from 2 to 5.5 on 10,000 equally spaced points plus both knots. We compared the median of three seven-run medians including setup on an Apple M4. Transport with local supplementary quadrature took 60.78 ms versus 3.41 ms for piecewise Chebyshev interpolation. Maximum absolute differences including both directions and additional near-knot probes were 5.25e-12 and 4.59e-11 respectively.

**Stability.** With eigenvalues 1 through 50, each repeated twice, and z=25.75, x ranged one standard deviation on either side of 100. The reduced system had maximum absolute CDF differences of 2.19e-15 forward and 1.72e139 backward over 21 points. Each direction used its own initial endpoint.

## 11. Formal verification

**Table 3. Scope of the Lean proofs.** Names omit the prefix `HGM.`. Each declaration specifies its hypotheses.

| Result | Selected declarations | Scope |
|---|---|---|
| Lemma 1, Theorem 1 | `Normal.Spectral.matrixCDF_eq`, `Normal.normal_reduced`, `Normal.analytic_U` | Gaussian model, open sectors |
| Theorem 2 | `flatness`, `Transport.Formal.curvature_zero`, `Transport.Path.path_independent` | Rational identity and paths within a sector |
| Theorem 3, Corollary 3 | `Fourier.theorem3`, `Fourier.initialState_restore`, `Fourier.corollary3` | Inversion off the knots and truncation |
| Theorem 4, Corollary 4 | `Connection.Crossing.fourier_connection`, `Connection.Frobenius.freedom`, `Connection.Stability.corollary4` | Local crossing, free data and stability |
| Theorem 5, Corollary 5 | `T5.DimensionBridge.theorem5_one_via_oaku`, `T5.DimensionBridge.corollary5_via_oaku`, `T5.CyclicBridge.rank_bound` | Global holonomicity and rank bound for the stated model |
| Corollaries 1–2 | `Transport.FiniteSpan.normal_bound`, `Transport.reduction` | Derivative span and radial reduction |
| Proposition 1 | `P1.propagator_bound`, `P1.IsPropagator.lower_le_sigmaMax`, `P1.safe_interval` | Perturbations with the same initial M |

The three-dimensional fixed-y equations in `Examples.Three.system_lower` and `Examples.Three.system_upper` derive the CDF and complete elliptic integral derivatives on both open sectors. The proof of `Reference.BivariateInversion.model_cdf` includes the Dirichlet integral limit. The separate density check uses `Reference.DirectionReference.zero_density` and `Reference.DirectionReference.density_formula`. These proofs concern exact identities and bounds. They do not certify the floating-point code, empirical stopping rules or timings.

## 12. Discussion and limitations

A single query can be answered by initialization at the target. Adding transport showed no general speed advantage here. Known knots also allow direct methods to split the interval and transform its endpoints. Exact path independence permits substantial path-dependent amplification of rounding errors. Minimal rank, explicit systems for general noncommuting pairs and end-to-end error bounds remain open.

**Experimental design.** In rerandomization, suppose the difference $D_0$ in covariate means between groups is approximately $N(0,\Sigma)$ with $\Sigma$ positive definite. Imposing upper bounds on both squared Mahalanobis and squared Euclidean distances gives an approximate acceptance probability of $F(x,y)$ with $Z=\Sigma^{-1/2}D_0$ and $B=\Sigma$. The accuracy of this approximation for finite samples requires separate study.

## 13. Conclusion

The finite system moves both thresholds and identifies additional data sufficient for local crossing. Practical use requires attention to direction and initialization cost, with direct evaluation as a comparator.

## References

1. N. G. Shephard. [Numerical Integration Rules for Multivariate Inversions](https://shephard.scholars.harvard.edu/sites/g/files/omnuum7741/files/numer91.pdf), §4.
2. T. Koyama and A. Takemura (2016). [Holonomic gradient method for distribution function of a weighted sum of noncentral chi-square random variables](https://doi.org/10.1007/s00180-015-0625-3). *Computational Statistics* **31**(4), 1645–1659. [Preprint](https://arxiv.org/abs/1503.00378).
3. E. Neuman and P. J. Van Fleet. [Moments of Dirichlet Splines and Their Applications to Hypergeometric Functions](https://arxiv.org/abs/math/9310222), Theorem 3.1.
4. C. F. Dunkl et al. [Real numerical shadow and generalized B-splines](https://arxiv.org/abs/1409.4941).
5. J. P. Imhof. [Computing the distribution of quadratic forms in normal variables](https://doi.org/10.1093/biomet/48.3-4.419), §3.
6. T. Oaku. [Algorithms for integrals of holonomic functions over domains defined by polynomial inequalities](https://arxiv.org/abs/1108.4853), Theorem 1.
