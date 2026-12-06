# An exact expansion by reflection for the band permanent

Let S be any centrosymmetric n by n matrix. Let i↦ī=n−1−i be reflection, choose one representative i<ī from each pair and retain the center separately if n is odd. Put Tᵢⱼ=(Sᵢⱼ+Sᵢⱼ̄)/2. For pair representatives set Qᵢⱼ=Sᵢⱼ−Sᵢⱼ̄. For a set I of such representatives write Ĩ for the union of the corresponding pairs. For every real θ the exact expansion is

    per(T+θ(S−T)) = Σ_{|I|=|J|} (θ²/4)^|I| per(T_{−Ĩ,−J̃}) per(Q_{I,J} ⊗ ones₂).

Here ones₂ has all four entries equal to one. In particular the polynomial is even. Its quadratic coefficient is (1/2)Σᵢⱼ Qᵢⱼ² per(T_{−{i,ī},−{j,j̄}}), which is nonnegative when T is entrywise nonnegative. If multiplying the rows and columns of Q by signs makes it entrywise nonnegative, every coefficient is nonnegative. Indeed each row or column sign occurs exactly twice. Without this hypothesis there are signed submatrix terms of either sign.

For a proof, extract the permanent by differentiating the product of linear row forms once in each column variable. For each column pair put x_j=u_j+w_j and x_j̄=u_j−w_j. Each row-pair product is the square of its common even linear form in the u variables (and the fixed center, if any), minus θ² times (Σ Qᵢⱼ w_j)². The derivative for a column pair is (∂²_u−∂²_w)/4. Select k odd row-products and k odd differentiations; the two negative signs cancel in degree 2k. The odd derivatives give the repeated matrix permanent for Q. All other pairs and the center give precisely the corresponding minor of T, with the normalizing powers of four for their derivatives. The k leftover factors give the displayed 4^−k.

For k=2 and the four entries a,b,c,d of a selected two by two submatrix of Q, its repeated permanent is 4[(ad)²+4abcd+(bc)²]. Write s=ΣQᵢⱼ², rᵢ=ΣⱼQᵢⱼ², cⱼ=ΣᵢQᵢⱼ², and b=ΣQᵢⱼ⁴. The unweighted sum of these repeated permanents over I,J is

    2s² + 4 tr((QQᵀ)²) − 6(Σrᵢ²+Σcⱼ²−b).

To see this, the sum of (ad)²+(bc)² is half of s²−Σrᵢ²−Σcⱼ²+b. Four times the sum of abcd is tr((QQᵀ)²)−Σrᵢ²−Σcⱼ²+b, by removing repeated row or column indices. The actual coefficients contain the displayed complementary minors of T.

## Exact natural sectors

For the natural path D put h_i=|2i−n+1| and ε_i=sign(2i−n+1). Then 2Tᵢⱼ=max(h_i,h_j) and 2(D−T)ᵢⱼ=−ε_i ε_j min(h_i,h_j). Order endpoints by increasing h, with any fixed tie order. Each edge's even part opens with weight one and closes with the later h. Its odd part opens with ε_i h_i at the earlier endpoint and closes with −ε_j at the later one, carrying one power of θ. Track unmatched rows, the two counts of unmatched marked ends and the total number of marked edges opened. Closing an end of either type multiplies by the count of eligible partners. The empty state after the last endpoint gives exactly the specified coefficient of per(2T+2θ(D−T)). Discarding partial states with more marked openings than the truncation degree cannot affect any retained coefficient. For fixed degree d this takes O(n²(d+1)³) integer arithmetic operations, with O(n(d+1)³) states per layer.

Positive diagonal scaling by the natural reflection-symmetric scales multiplies each coefficient by the same product. Thus its contribution to the normalized stochastic permanent follows by dividing the integer sector by 2ⁿ per(D) and multiplying by the certified natural F₀ interval. Orders 21–124 are included. At n=75, the cumulative lower bounds at degrees 0, 2, 4 and 6 are 1.028621307383, 1.161641540880, 1.186182904529 and 1.191166547851. The degree-eight truncation misses at most 0.000236988188 of the full value. Sign coherence of the natural odd block proves the positivity used in this remainder statement.

Run `node verify-natural-reflection-spectrum.js` to check the complete expansion, including odd dimensions with a fixed center, signed nonsymmetric matrices and the quartic trace identity. Run `node natural-reflection-spectrum.js 21 124 8` for the table. The calculations provide a reference for comparison with permuted bands. They do not supply an unrestricted inequality in the outstanding dimensions.
