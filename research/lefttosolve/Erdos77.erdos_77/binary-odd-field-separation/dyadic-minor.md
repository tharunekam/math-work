# A dyadic minor for every restricted Walsh table

For any set $X$ of $t$ distinct binary labels in dimension $d$, a specific choice of $t$ columns of the unnormalised Walsh table works in characteristic zero and in every odd characteristic simultaneously. The integer Smith factors of the selected square minor are the powers $2^{|S|}$ indexed by a down-set $D(X)$ of size $t$. For $t>0$ its inverse therefore has least positive common denominator $2^{\max_{S\in D(X)} |S|}\le 2^{\lfloor\log_2t\rfloor}\le t$.

## Selecting the columns

View the two sections of $X$ at its last coordinate as shorter-label sets $X_0,X_1$. Put $U=X_0\cup X_1$ and $I=X_0\cap X_1$, and define

$$
D(X)=\{(S,0):S\in D(U)\}\cup\{(S,1):S\in D(I)\}.
$$

At dimension zero take $D(X)=X$. Induction gives $|D(X)|=|X|$ and $X\subseteq X'\implies D(X)\subseteq D(X')$. Since $I\subseteq U$, this also proves inductively that $D(X)$ is a down-set. This is iterated coordinate downshift. For its classical connection with lexicographic standard monomials see Mészáros and Rónyai, *Standard monomials and extremal point sets*, [publication record](https://www.sciencedirect.com/science/article/pii/S0012365X19304674).

## Integer matrix factorization

Let $E(x,S)=\mathbf1_{S\subseteq\mathrm{supp}(x)}$ and put $E_X=E[X,D(X)]$. This square matrix has determinant $\pm1$. Keep one row per $u\in U$, preferring the copy with last coordinate zero whenever available. For $i\in I$ subtract that zero copy from the one copy. The new duplicate rows vanish on all columns with last bit zero; their block on last-bit-one columns is $E[I,D(I)]$. The upper left block is $E[U,D(U)]$. Induction proves the determinant claim, including the empty determinant one.

For $S\in D(X)$, expand $H(x,S)=\prod_{j\in S}(1-2x_j)$. This gives

$$
H[X,D(X)]=E_X\,\operatorname{diag}_{T\in D(X)}((-2)^{|T|})\, Z,\qquad Z(T,S)=\mathbf1_{T\subseteq S}.
$$

Closure under subsets ensures that the matrix product includes all terms of the expansion. The zeta matrix $Z$ is unitriangular for any order extending inclusion. The two outside factors are integral unimodular. Removing signs and sorting the powers of two gives the stated Smith factors. A down-set containing $S$ has at least $2^{|S|}$ elements. Translation of the selected columns by any cube label multiplies individual Walsh rows by signs and hence preserves these conclusions.

## A distinction between the selected and full matrix

The rectangular table can have smaller nonzero Smith factors. Let $X=\{(a,b,ab):a,b\in\{0,1\}\}$. The recursion selects the four characters of the first two coordinates, with factors $1,2,2,4$. Taking the constant and the three coordinate characters instead gives determinant of magnitude $8$. Subtracting the constant from every nonconstant column makes every such column even. Thus every four-row minor is divisible by $8$, and the rectangular matrix has factors $1,2,2,2$.

The common basis and its translates also give the field-simultaneous basis input to the sampling argument for the Ramsey graph. The rank of a random sample still requires the concentration and large-prime arguments in the main paper and tensor supplement.
