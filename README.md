# The Ising model in dimension $d$

[**Read both formulas on one page (PDF)**](docs/HypercubicIsing.pdf) · [Lean 4 proofs](Hypercubic.lean) · [Verify the proofs](#verify-the-proofs)

These exact formulas apply to the nearest-neighbor Ising ferromagnet on a periodic hypercubic lattice in every integer dimension $d\ge 1$. The reduced coupling $K\ge 0$ and uniform reduced field $h\in\mathbb R$ are finite. Set $h=0$ for zero field.

On $\Lambda_L=(\mathbb Z/L\mathbb Z)^d$, let $e_a$ be the unit step along axis $a$. Reduce each coordinate to $0,\ldots,L-1$ **after** any shift.

```math
\begin{gathered}
 q=e^{-2K},\qquad s=\sqrt{1-q^2},\qquad \rho=e^{-2|h|},\\[4pt]
 \omega_L(x,a)=2^{\,d\left(\sum_{j=1}^{d} L^{j-1}x_j\right)+a-1}.
\end{gathered}
```

## Finite partition function

For side $N\ge 3$, each bond contributes $K\sigma_x\sigma_{x+e_a}$ to the exponent and each spin $\sigma_x=\pm1$ contributes $h\sigma_x$.

```math
\begin{aligned}
 Z_{d,N}(K,h)
 &=\frac{e^{dK N^d}}{2\pi}\int_0^{2\pi}
 \prod_{x\in\Lambda_N}\,\Biggl[e^h+e^{-h}
 \prod_{a=1}^{d}\,
 \bigl(q+s e^{i\omega_N(x,a)\theta}\bigr)
 \bigl(q+s e^{-i\omega_N(x-e_a,a)\theta}\bigr)
 \Biggr]\,d\theta .
\end{aligned}
```

## Thermodynamic pressure per spin

Take the limit at fixed $d$ using natural logarithms. For each $n\ge 2$, mark only the origin.

```math
L=n+1,\qquad r_n=1-\frac{1}{2n},\qquad z_n(t)=r_n e^{it},
\qquad \epsilon_x=\begin{cases}-1 & x=0,\\ +1 & x\ne0.\end{cases}
```

```math
\begin{aligned}
 p_d(K,h)
 &=\lim_{N\to\infty}\frac{\log Z_{d,N}(K,h)}{N^d}\\[4pt]
 &=dK+|h|+\sum_{n=2}^{\infty}\frac{3}{2(n-1)(n+2)}
 \Biggl\{1-\frac{1}{2\pi}\int_0^{2\pi}\\[-2pt]
 &\quad \Biggl[1+2\sum_{k=1}^{n-1}
 \frac{(n-k)(n+1-k)}{n(n+1)}
 \left(\frac{\rho}{r_n}\right)^k\cos(kt)\Biggr]\\[5pt]
 &\quad {}\times\operatorname{Re}
 \frac{
 \displaystyle\int_0^{2\pi}\!
 \prod_{x\in\Lambda_L}\,\Biggl[1+\epsilon_x z_n(t)
 \prod_{a=1}^{d}\,
 \bigl(q+s e^{i\omega_L(x,a)\theta}\bigr)
 \bigl(q+s e^{-i\omega_L(x-e_a,a)\theta}\bigr)
 \Biggr]\,d\theta
 }{
 \displaystyle\int_0^{2\pi}\!
 \prod_{x\in\Lambda_L}\,\Biggl[1+z_n(t)
 \prod_{a=1}^{d}\,
 \bigl(q+s e^{i\omega_L(x,a)\theta}\bigr)
 \bigl(q+s e^{-i\omega_L(x-e_a,a)\theta}\bigr)
 \Biggr]\,d\theta
 }\,dt\Biggr\}.
\end{aligned}
```

Evaluate the two integrals in $\theta$ separately, divide, then take the real part. The denominator is nonzero for every $t$. The series converges absolutely and uniformly in $d,K,h$, including at criticality. For $M\ge 1$, truncation through $n=M$ gives an absolute error of at most $3/[2(M+1)]$.

The finite integral uses the binary Fourier method of [Rabinovich (1994)](https://doi.org/10.1016/0378-4371%2894%2990145-7). The pressure formula applies third-order Cesàro averaging to the [high-field expansion](https://arxiv.org/pdf/1510.06172v1#page=2).

## Verify the proofs

Use Linux or WSL with Git, Bash and [elan](https://lean-lang.org/install/). Run the following in a terminal with `lake` on your `PATH`.

```bash
git clone https://github.com/NERV-WMY/ising-hypercubic-formulas.git
cd ising-hypercubic-formulas
lake exe cache get
bash verify
```

The [toolchain](lean-toolchain) pins Lean 4.33.1. The [manifest](lake-manifest.json) pins Mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d` and fixes its dependencies. The cache command downloads compiled dependencies. For a build alone, run `lake build`.

The [verification script](verify) builds the project with `--trust=0` and warnings as errors, scans the sources for proof placeholders, prints the main statements, audits their dependencies on axioms and runs `lake env leanchecker -v Hypercubic`. A successful run exits with status zero. The audit covers 234 public theorems and lemmas plus five declarations generated for the recursions. It permits only `propext`, `Classical.choice` and `Quot.sound`.

### Reading the Lean statements

Import `Hypercubic` to use the proofs. The dimension `D` and reduced field `H` in Lean correspond to $d$ and $h$ above. Lean numbers the axes from zero and starts the series at $j=0$, so $n=j+2$.

| Result | Declaration in the `Hypercubic` namespace |
| --- | --- |
| Physical spin sum and pressure per spin | [`fieldSpinSum`](Hypercubic/Partition.lean) and [`fieldPeriodicPressure`](Hypercubic/General.lean) |
| Expanded finite integral and exact grid sum | [`long_partition`](Hypercubic/Long.lean) |
| Expanded thermodynamic limit | [`long_pressure_limit`](Hypercubic/Long.lean) |
| Uniform absolute convergence and truncation bound | [`uniform_all_dimensions`](Hypercubic/Long.lean) and [`field_truncation_refined`](Hypercubic/Accuracy.lean) |
| Evaluation by finite recursions | [`elementary_partition`](Hypercubic/WordPartition.lean) and [`elementary_field_limit`](Hypercubic/WordDegree.lean) |
