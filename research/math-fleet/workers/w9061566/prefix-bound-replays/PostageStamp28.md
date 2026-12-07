# A four-element suffix certificate for covers of 0 through 328

Every finite set $T$ of nonnegative integers satisfying $[0,328]\subseteq T+T$ has at least **29 members**. This argument uses the published unrestricted two-stamp ranges for 1 through 24 positive denominations and an integer enumeration of the four largest coordinates. It requires no multiplicity hypothesis.

Suppose $T$ has at most 28 members. Delete members exceeding 328 and pad within $[0,328]$ to size 28. Write its elements as $0=a_0<a_1<\cdots<a_{27}$. The exact ranges in Table 4 of Kohonen and Corander imply $a_j\le R(j-1)+1$ for $1\le j\le25$, because earlier elements must cover every target below $a_j$. With these 26 coordinate bounds, the first 26 elements can contribute at most 78 unordered pairs with sum at least 223. The counts by larger index $18,\ldots,25$ are $1,3,5,8,10,13,17,21$. If $a_{26}>301$, the first 26 elements alone must cover $223,\ldots,301$, which has 79 targets. Thus $a_{26}\le301$. These arguments give the following upper bounds. [Kohonen and Corander, *Addition Chains Meet Postage Stamps*, Journal of Integer Sequences 17 (2014), Article 14.3.4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Kohonen/kohonen2.pdf).

```text
U = [0, 1, 3, 5, 9, 13, 17, 21, 27, 33, 41, 47, 55, 65,
     73, 81, 93, 105, 117, 129, 141, 153, 165, 181, 197, 213, 301, 328].
```

### An upper bound for each fixed suffix

Fix a suffix $Z=(a_{j+1},\ldots,a_{27})$ and write $z=a_{j+1}$. For an integer $t\in[0,328]$, set $I=[t,328]$ and $B=(Z+Z)\cap I$, as a set of distinct integers. Consider a remaining index $i\le j$ and a potential value $v=a_i$. There are three ways its pairs can add targets outside $B$ to the cover.

1. Its diagonal can contribute one if $2v\in I\setminus B$.
2. Each fixed $b\in Z$ can contribute one if $v+b\in I\setminus B$.
3. For an earlier index $r<i$, a necessary condition for $a_r+v\in I$ is
   $$
   \max(r,t-v)\ \le\ \min(U_r,\ v-(i-r),\ 328-v).
   $$
   Indeed, $r\le a_r\le U_r$, and strict sorting gives $a_r\le v-(i-r)$. Charge one possible target for each earlier index that passes the test.

Let $g_i(v)$ be the sum of these three counts. The union of covered targets in $I$ has size at most
$$
|B|+\sum_{i=0}^j g_i(a_i).
$$
The fixed suffix contributes $B$ itself. Every other pair has either a unique unfixed element, or a unique larger unfixed index for a pair of two unfixed elements. The count can assign more than one pair to the same target. This only enlarges the upper bound.

Calculate the maximum of the displayed sum by dynamic programming over strictly increasing coordinates. The domain is $i\le v\le H_i$, where $H_i=\min(U_i,z-(j+1-i))$. Define $D_0(0)=g_0(0)$ and
$$
D_i(v)=g_i(v)+\max_{i-1\le u<v,\ u\le H_{i-1}} D_{i-1}(u).
$$
A running prefix maximum evaluates each row. If $|B|+\max_v D_j(v)<329-t$, the suffix cannot extend to a cover of $I$. All counts and comparisons are integers. The implementation stores the diagonal contribution with the earlier-index count, then subtracts it when the diagonal already belongs to $B$. This gives the same $g_i(v)$.

### Finite calculation

Starting with the empty suffix, visit candidate coordinates in descending index order. At index $i$ consider every integer
$$
i\le a_i\le\min(U_i,a_{i+1}-1)
$$
with the upper bound $U_{27}$ at the first step. Test each nonempty suffix against these cutoffs, stopping at the first failure.

```text
223 211 229 205 239 199 251 187 175 259 163 271 151
283 139 295 127 307 109 319 97 79 61 43 25
```

| Fixed coordinates | Suffixes examined | Suffixes surviving every cutoff |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 302 | 107 |
| 2 | 25,962 | 3,688 |
| 3 | 697,021 | 4,844 |
| 4 | 842,856 | 0 |

All possible covers occur in the initial search domain and pass every upper-bound test along their actual suffix. The empty fourth row of survivors therefore proves the stated lower bound. For a source-level replay, compile the accompanying reference evaluator and run its prescribed case.

```sh
c++ -std=c++17 -O3 ordered-tail-28.cpp -o ordered-tail-28
./ordered-tail-28 328 4 0
```

The reference source SHA-256 is `b4e462345fb0072448c2c9a40285534812f9aa4dcf1e8503b2a3777bc9d701a3`. This certificate relies on the external published postage-stamp tables and on replay of the finite calculation. The separately checked Lean prefix-counter result has a different set of inputs and establishes its own stated bound.
