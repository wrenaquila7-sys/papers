# An exponential spatial weight for the signed Goldbach estimate

We estimate the first Cauchy factor in physical space. This uses the same signed arithmetic hypothesis and odd-composite upper coefficient as the [odd-profile estimate](ODD_PROFILE_WINDOW.md). The exponential spatial weight is applied to the full small-divisor difference before splitting its Fourier transform. [Earlier two-group estimate](SEPARATE_GROUPS21_v2.md)

Let $V$ be the factors of size at most $b$, let $s=\sum V/b$, and put $z=(x-1/2+\sum V/2)/b$, where $x$ is the mass of the chosen large group. The support in $z$ is contained in the union $I$ of intervals of length $\rho=H/b$ centred at the signed half-sums of $v/b$. Let $q>0$ and $\phi(z)=1/\cosh(2qz)$. For $D=D_Vg(x)$ write
\[
 |D|=\sqrt{\phi(z)}\;\big\|(e^{qz}D,e^{-qz}D)/\sqrt2\big\|_2 .
\]
Split the vector-valued Fourier transform by the old nonnegative frequency multipliers of sum one, including their dyadic tail. Then take the triangle inequality on the original support and Cauchy in $x$ and $V$ separately for each summand. This preserves the full support localization in the first factor. In the second, the shifted frequency has imaginary part $q/b$ or its negative. Recentering removes all phase moduli and an individual squared increment is exactly $2(\cosh(qv/b)-\cos(tv))$. For the two real Fourier signs the energies agree by reflection.

### The centred gaps

At intensity $w(bv)=\lambda\min(1,Bv/r)$ on $0<v\le1$, where $B=b/\varepsilon$, suppose $r/B\le\rho$. Every point exceeding $\rho$ has exactly the intensity $\lambda\,dv/v$ of the dominating constant-intensity process. Write $X$ for the total of that process. The centred hull has weighted length $H_q(\rho+s)$, where $H_q(t)=\arctan(\sinh(qt))/q$. This is increasing. At a point $v>\rho$ write $Y$ for the sum of larger points, $T$ for the sum of smaller points. The left and right holes have centres $-Y/2,Y/2$ and length $d=(v-\rho-T)_+$. For the largest point there is just one hole. These are disjoint apart from endpoints, as in the previous support calculation. Under coupling to the dominating process, $Y$ stays the same and $d$ only decreases. This gives a valid lower bound for the removed weighted length despite the centering of the cover.

At an inserted point in the dominating process, $T/v$ has density $c x^{\lambda-1}$ for $0<x<1$, where $c=e^{-\lambda\gamma_E}/\Gamma(\lambda)$. Put $m=v^\lambda$ and $D_2=6(v-\rho)^2/((\lambda+2)(\lambda+3))$. Then $m=\Pr(Y=0)$, $D_2=\mathbb E d^3/\mathbb E d$, and $\mathbb E Y^2=\lambda(1-v^2)/2+\lambda^2(1-v)^2$. The function $t\mapsto\operatorname{sech}(q\sqrt t)$ is convex, since the magnitude of its negative derivative is a positive constant times $\operatorname{sech}(u)\tanh(u)/u$, decreasing in $u$. Use Jensen with length-biased $d$ and a uniform position in each gap. The expected square of twice that position about the origin is $D_2/3$ in the central gap and $\mathbb E[Y^2]/(1-m)+D_2/3$ conditional on a noncentral gap. Therefore the total expected gap length with weight $\phi$ is at least
\[
 G_q=\frac{c}{1+\lambda}\int_\rho^1(1-\rho/v)^{1+\lambda}
 \left[m\operatorname{sech}(q\sqrt{D_2/3})+
 2(1-m)\operatorname{sech}\!\left(q\sqrt{D_2/3+
       \frac{\lambda(1-v^2)/2+\lambda^2(1-v)^2}{1-v^\lambda}}\right)\right]\,dv .
\]
At $q=0$ this gives the original gap integral. With $P(s)$ the nondecreasing two-large-group parity bound, the new geometric first factor is at most
\[
     A_q=\mathbb E\,P(X)^2 H_q(\rho+X) - P(0)^2G_q.
\]
Here domination of the hull uses only its total; the subtraction uses the independently controlled larger-point gaps. The empty-large-group contributions retain the preceding estimate.

### The second factor

In the clipped Euler integral the only extra exponent is
\[
 E_r=\frac{2}{\lambda}\int_0^1 (\cosh(qv)-1)
             \max(1,r/(Bv))\,dv/v .
\]
It is independent of the real frequency. All finite $r$ can use the maximum at the largest $r$. In the spectrum replace $P_{\rm sp}(y)=D_{\rm sp}(y)/y^3$ by $P_{\rm sp}(y+iq/B)$ for the centred shape. This normalization also applies to rational odd quadratic splines with unit negative core slope. If $D_{\rm sp}(z)=\sum d_k\cos(kz/2)$, the square modulus on the shifted line has the cosine coefficients from
\[
 \tfrac12\sum_{i,j}d_i d_j\left[
 \cos((i-j)y/2)\cosh((i+j)q/(2B))+
 \cos((i+j)y/2)\cosh((i-j)q/(2B))\right].
\]
The denominator is $(y^2+(q/B)^2)^3$. The two vanishing real Taylor coefficients of $D_{\rm sp}$ also hold on the complex line. For the infinite frequency tail a clipped scale $r=1/Y$ on each $[Y,2Y]$ gives $K(ry)\le K(2)$ and $\sum |d_k|\cosh(kq/(2B))$ bounds its numerator. All scales then obey the same small-jump coupling bound.

At $h=1/12000$, $1/b=33/2$, $q=3/5$ and radius 12, the two contributions are below .576895407 and .003067651. Their sum times $3.440568/2$ is below .997701168. The lower proportion thus exceeds $1/436$. For the radius-$R$ table, the listed half-unit constants are $B''$ on $[1/2,R]$. Its core has $B(t)=-t$; $\int B''=1$ and $\int tB''=0$ give zero value and derivative after $R$. Odd reflection defines the negative half. Twice integrating by parts gives the cosine polynomial in the spectral verifier. [Rational profile](checks/spline23_12000.json) · [Outward program](checks/spatial23_verify.py) · [Output](checks/spatial12000_23.out). The proof keeps the earlier arithmetic comparison and the switched-prime transfer.
