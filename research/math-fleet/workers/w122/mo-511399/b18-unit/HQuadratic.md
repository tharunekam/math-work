# The B18 quadratic input and input 40 do not coincide

There is no positive integer $b$ for which both 40 and $518400b^2+23040b+276$ are inputs for $(8,b,518400b^3+38880b^2+969b+8)$.

Write $q=40b+1$. The pair of conditions is
$$108q^2-107z^2=1,\qquad v^2-2(36q-4)^2=161.$$
Put $\alpha=215+12\sqrt{321}$, $\beta=3+2\sqrt2$. Positive solutions of the first equation give $H=(18+\sqrt{321})\alpha^n$ and $36q=H+3/H$. Indeed balancing a norm-three element by $\alpha$ gives an absolute coefficient of $\sqrt{321}$ at most 1, hence the two seeds $18\pm\sqrt{321}$, adjacent in the same orbit. The norm-161 reduction and congruences in Families.md give $G=G_0\beta^m$, $G_0=13+2\sqrt2$ or $17+8\sqrt2$. Then
$$36q=4+(G-161/G)/(2\sqrt2).$$
For a positive $b$ this implies $0<2\sqrt2 H/G-1<12/G<\beta^{-m}$. In fact $2\sqrt2 H-G=8\sqrt2-6\sqrt2/H-161/G$, which is positive already at the required positive parameters. As $H<G$, $18+\sqrt{321}>G_0$ and $\alpha>\beta$, we have $0\le n<m$.

Use Matveev's real three-logarithm theorem in the degree-four compositum, for $\alpha,\beta,\eta=2\sqrt2(18+\sqrt{321})/G_0$ with exponents $n,-m,1$. One may use logarithmic height factors 15,4,40, respectively. For the units use $4h(\alpha)=2\log\alpha$ and $4h(\beta)=2\log\beta$. The height triangle inequality for the quotient gives $h(\eta)<\log3+\log36+\log29<10$. These constants also bound the absolute real logarithms. The explicit coefficient $1.4\cdot30^6\cdot3^{4.5}\cdot4^2(1+\log4)\cdot15\cdot4\cdot40$ is below $10^{18}$. Thus $m<10^{18}(1+\log m)$, giving $m<10^{22}$. The form is nonzero by the strict positive bound above. The version of Matveev used here is stated as Theorem 4 of Bravo and Luca, Journal of Integer Sequences 17 (2014), Article 14.8.3. [Theorem 4](https://www.maths.tcd.ie/EMIS/journals/JIS/VOL17/Bravo/luca37.pdf)

Set $\tau=\log\alpha/\log\beta$ and $\mu=\log\eta/\log\beta$. For each seed the verifier encloses the logarithms by directed 384-bit dyadic arithmetic. Its positive $\operatorname{atanh}$ expansion uses 200 terms after binary range reduction, with argument at most $1/3$. The omitted tail is at most $2(1/3)^{401}/(401(1-1/9))<2^{-384}$. With
$$p=876909806322242584042342,\qquad Q=254918604218019254497949,$$
it verifies the exact inequalities $\|Q\mu\|-10^{22}|Q\tau-p|>1/16$ for both seeds. Consequently $|n\tau-m+\mu|>1/(16Q)$. The earlier upper bound gives $m\le36$ since $5^{36}>16Q$ and $\beta>5$. The endpoint $m=36$ is harmless. Exact integer recurrences for $0\le n,m\le36$ give just the degenerate $b=0$.
