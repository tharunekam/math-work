# Signed triples with one old and two high sites

Let A be a B₃ set of natural numbers. A record consists of a shell tag j and sites x,y,z in A, with z distinct from both positive sites. Its output is x+y−z as an integer. The positive sites x and y may coincide. Let R contain distinct records and let P be any finite integer palette containing their outputs.

If a directed high pair (y,z) occurs in several records, require all those records to have the same shell tag. Then

* |R| ≤ 2 |P ∖ A|.
* If x ≤ y in every record, |R| ≤ |P ∖ A|.
* Alternatively suppose z determines the shell and within each shell the allowed old sites and the allowed high-positive sites are disjoint. Again |R| ≤ |P ∖ A|. The ordering of x and y can vary between records in this version.

To prove these statements, compare records with the same output. The checked `ProperPairShadow.signed_injective` gives the same negative site z and the same positive pair-sum. Equality a+b=c+d for sites in A gives equality of the unordered positive pairs. In fact, if a differs from c and d, compare c+d−a=b and b+c−c=b. The same signed lemma forces a=c. If a is one of c,d, cancellation gives the other positive site. Comparing a proper output equal to a site t with t+x−x gives z=x, which proves the exclusion of A.

The value and the bit indicating x≤y determine the three ordered sites. The directed high edge then determines the tag. If x≤y is compulsory, the bit is constant. Under the local separation alternative the negative site gives the tag, where exchanging the roles would make one site's allowed old and high-positive roles overlap. The general factor two is attained by the B₃ set {0,1,4} and the same-tag records (x,y,z)=(0,4,1) and (4,0,1), both of value 3. Arbitrarily many tags for the same directed high pair would destroy any uniform bound if they could repeat the very same triple.

## A finite mixed-shell inequality

Take finitely many disjoint high-site shells H_j of A and arbitrary old sets O_j disjoint from H_j. Choose any set E_j of ordered pairs (y,z) of distinct sites of H_j. The old sets may differ or overlap between shells. For any finite P, form the records with x in O_j and x+y−z in P. Then

```
sum_j sum_(y,z) in E_j |O_j ∩ (P−y+z)| ≤ |P ∖ A|.
```

All charges on the left compete for a *single* palette, including sites chosen from widely separated high shells. More generally when the globally oriented condition x≤y holds, the high shells may overlap provided a directed high pair belongs to only one E_j.

For an integer threshold H≥0, a set O of s old sites in [0,h], and high edges oriented with 0<y−z≤H−h, this yields the exact one-sided estimate s times the number of selected edges ≤ H+1−|A∩[0,H]|. It holds with any number of high shells. Fractional weights also follow by summing the per-value multiplicities against any nonnegative weight on P. These finite inequalities hold without a cubic growth hypothesis.

The independent exhaustive replay `checkers/mixed-shell-charge.js` inspects every nonempty subset of [0,16] and its unordered triples including repetitions. Exactly 967 subsets satisfy B₃. Across them it checks 16,712 ordered proper records, 6,824 singleton fibers, and 4,944 double fibers. Imposing x≤y leaves exactly one record in each of the 11,768 occupied fibers. Every occupied value avoids its original set.

## Exact mixed Fourier identity

Write S_F(t)=∑_{x∈F} exp(2πitx). For pairwise disjoint high shells H_j and old sets O_j⊆A∖H_j, the Fourier coefficients of

    S_{O_j}(t) ( |S_{H_j}(t)|² − |H_j| )

are the indicators of the proper signed outputs from shell j. All outputs within that shell are distinct, and different shells have disjoint output sets. Parseval therefore gives the identity

    ∫₀¹ |∑_j c_j S_{O_j}(t)(|S_{H_j}(t)|²−|H_j|)|² dt
      = ∑_j |c_j|² |O_j| |H_j| (|H_j|−1).

These polynomials are also orthogonal to S_F for every finite F⊆A. More generally, for arbitrary complex site weights f_j on the old sites and g_j,h_j on the high sites, replace the centered product by S_{f_j}(S_{g_j}·conj(S_{h_j})−⟨g_j,h_j⟩). Its squared norm is exactly

    (∑_{x∈O_j}|f_j(x)|²)
    · [ (∑_{y∈H_j}|g_j(y)|²)(∑_{z∈H_j}|h_j(z)|²) − ∑_{y∈H_j}|g_j(y)h_j(y)|² ].

The cross-shell inner products remain zero with arbitrary separate coefficients. This follows before any analytic approximation since each nonzero Fourier coefficient is one product of three input-site coefficients.
