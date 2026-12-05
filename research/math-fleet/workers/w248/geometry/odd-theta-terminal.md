# Every large odd level with few terminal translation contacts has strict terminal descent

Let g_D be the size of the **original signed** terminal sphere in SL₂(Z/n), with the registered S,S⁻¹,T,T⁻¹ generators. Let e be the number of undirected horizontal translation edges inside that terminal sphere; count each once by its positive orientation x→xT. For every odd modulus n≥3,

    4000e ≤ g_D   implies   4000 g_D ≤ 3999 g_{D−1}.

There is no restriction on g_D, on the upper-tail volume or on the incidence rank. In particular, a signed terminal reversal of any size must have more than one T-horizontal edge per 4000 terminal vertices.

The exact projective comparison is stronger. For a projective rank f=h_d, its predecessor size p=h_{d−1}, its horizontal translation count e_t, and its upward edge counts a_s and a_t (rotation and both translations respectively), every odd n and d≥4 with that rank occupied satisfy

    (997/20000) f ≤ 8(p−f) + 10 e_t + 3 a_s + 5 a_t.

At the terminal rank the two upward terms vanish. For instance, a projective terminal nondecrease requires at least 997/200000 horizontal translation edges per terminal point.

## The two-step translation marked graph

Let s denote the projective rotation, t the positive translation, u=t² and R=st. At odd n, the marked parity lift P=SL₂(F₂)×Q_n is a quotient of level 2n, with the same images of the standard marked generators. Let J={1,s mod 2}×Q_n, of index three. Use right-coset representatives 1,R,R². The Schreier corrections for right multiplication by s,t,t⁻¹ are given below. In each cell the left entry is the resulting representative index, and the right entry is the correcting word in s,u,u⁻¹ placed before it.

| Current | s | t | t⁻¹ |
|---|---|---|---|
| 0 | 0, s | 1, s | 1, u⁻¹s |
| 1 | 2, su | 0, su | 0, s |
| 2 | 1, u⁻¹s | 2, u⁻¹s | 2, su |

These are identities of integral projective matrices, verified by ordinary multiplication, and hence hold simultaneously in the level n and modulo-2 projections. The nine correcting words use s nine times and u or u⁻¹ six times. One can also see the finite-index congruence assertion directly: Γ(2) is generated projectively by t² and s t² s⁻¹. Indeed its first column has an odd upper and even lower entry. Even integral row multiples reduce the larger absolute value below the smaller, because the two coordinates have opposite parity. The terminal triangular matrix is an even translation up to sign.

For B⊂Q_n, write s₀=|Bs∖B| and v=|Bu∖B|=|Bu⁻¹∖B|. Lift it to the union of the three represented translates of ({1,s mod 2}×B) inside P. This has 6|B| elements. The portion of its exterior reached from one such translate under each generator is bounded by twice the sum of the one-letter deficiencies along the corresponding correction word. Summing gives exterior ≤18s₀+12v. The signed expansion bound R(1/2)=997/20000 from fc0f75a225a87945e068b92cf4285af1b7accaaf descends to P. Thus, whenever |B|≤|Q_n|/2,

    (997/20000)|B| ≤ 3s₀+2v.

For the projective B equal to an occupied rank d≥4, its size does not exceed half the group: h_d≤h_{d−1}+h_{d−2} by the shortlex Fibonacci recurrence, and the three ranks are disjoint.

## Incidences at an actual odd rank

Take B=F, the sphere at d; let P₀ be its predecessor sphere. The total number of F-to-P₀ edges is 2f−2e_t+s₀−a_s−a_t. The rotation edges entering the next rank count in both s₀ and a_s; there are 2f−2e_t outgoing translating incidences before their upward contribution is removed. A vertex of P₀ has a predecessor of its own and hence at most two neighbors in F. Define the missing number of these slots by m=2p−#(F-to-P₀ edges), a nonnegative integer. Then

    s₀+m=2(p−f)+2e_t+a_s+a_t.

For the u-deficiency, use both directions and reindex by the common midpoint. Twice v counts the vertices y for which exactly one of yt and yt⁻¹ lies in F. At a midpoint in F the indicator is bounded by its number of translating neighbors in F, summing to 2e_t. A midpoint above F contributes only if it lies in the next rank, and these contributions sum to at most a_t. For each midpoint in the preceding rank the indicator is at most two minus its number of translating neighbors in F. Their total is at most 2p−(2f−2e_t−a_t). All other midpoints contribute zero. Hence

    v ≤ p−f+2e_t+a_t.

Combining this with s₀≤2(p−f)+2e_t+a_s+a_t proves the displayed all-radius inequality and hence its zero-upward terminal case.

## Return to the signed marking

Write f_S,p_S,e_S for the signed terminal rank, penultimate rank and horizontal translation count. If f_S≥4000 the two diameters coincide, because any signed rank strictly above the projective diameter consists only of boundedly many exceptional pure-translation fibers. The common diameter is at least four since the trivalent three-ball has at most 22 points. Every projective terminal vertex then has both lifts at the common terminal rank. In particular twice every projective horizontal T-edge occurs in e_S. The signed cutoff comparison gives f_S≤2f+4 and 2p≤p_S+8, where the latter is a conservative per-rank bound. Therefore

    p_S−f_S ≥ (997/160000)(f_S−4) − (10/8)e_S − 12.

When f_S≥4000 and e_S≤f_S/4000, the right side exceeds f_S/1000, which is sufficient.

If f_S<4000, the contact hypothesis forces e_S=0. Thus both F_S T and F_S T⁻¹ lie in P_S. Each has size f_S. If p_S=f_S the two translates coincide, so F_S T²=F_S. Since T has odd order n, its square generates the same cyclic group and F_S T=F_S, contradicting F_S T⊂P_S. Therefore p_S≥f_S+1, implying the stated 4000/3999 comparison at f_S≤3999, at every odd n≥3.

In fact the purely cyclic count at any odd terminal rank gives p_S≥ f_S + k − 2e_S, where k is the number of nonempty, non-full translation cosets meeting F_S. The union of F_S T and F_S T⁻¹ has size f_S+|F_S T²∖F_S|. Each of the k incomplete orbits contributes at least one to the latter term since T² generates T; at most 2e_S union points can remain inside F_S, and every other point lies in P_S. When e_S=0, each active odd cycle of length n has at most (n−1)/2 selected positions, giving p_S≥(1+2/(n−1))f_S. This argument uses only the true terminal distances and the parity of the translation order.

The executable odd_theta_terminal.js checks the matrix table, the finite signed recursion, and the two incidence inequalities on every physical projective radius d≥4 at odd levels through a requested argument. Its default bound 65 gives 578 checked ranks. The Schreier and incidence arguments themselves cover arbitrary odd levels.
