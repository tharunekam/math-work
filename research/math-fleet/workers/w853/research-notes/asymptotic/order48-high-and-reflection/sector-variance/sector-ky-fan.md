# Sectorwise Ky Fan refinement

Let B=X−Y−F be the centered signed stochastic matrix, with X=PV B₀ VP, Y=PV J VP and F=PV E VP. Here P=I−J, E has zero diagonal, V is positive diagonal and all matrices commute with reversal. Let n be even and m=n/2. The reflection-even and reflection-odd subspaces both have dimension m before projection, and the even subspace of 1-perp has dimension m−1.

For a rank k orthogonal projector Q contained in either sector and in 1-perp, write σ for the sector sign and put η=tr(RVEV)/2. Since tr(VEV)=0, the trace of VEV on that whole sector is ση. Hilbert–Schmidt Cauchy–Schwarz applied to Q−(k/m)I_sector therefore gives

    tr(QF) ≤ (k/m)ση + √(k(m−k)/m) · vmax² ‖E_σ‖F.

The matrix Y is positive, rank at most one, and has support entirely in the even sector. Its trace is Var(V). The sectorwise bottom-k eigenvalue sum of X, restricted to 1-perp, is at least vmin² times the corresponding bottom-k positive natural sum. This follows by min–max. On the even centered sector factor X with H=PVP acting on 1-perp, so H≥vmin I and the nonzero eigenvalues coincide with those of B₀^(1/2)H²B₀^(1/2). On the odd sector the projection is the identity. The same argument gives the statement in each sector.

For each k_even=0,…,m−1 and k_odd=0,…,m, add the two bounds. Use Var(V) only when k_even>0, subtract the two certified bottom natural eigensums, and upper bound (k_even−k_odd)η/m according to its sign. The maximum over those pairs bounds the total absolute negative eigenvalue sum of B. Taking the smaller of this result and the pre-existing joint Ky Fan bound is valid. This proof identifies a place where the exact signed reflection-sector quadratic certificates can improve a bound without changing the positive Fourier majorant. Numerical improvement in a specific energy remains to be measured.

For a simple enclosure of tr(RVEV), write a_d for Σh_i²/n² over those i with |n−1−2i|=d, so tr(RE)=Σa_d δ_d. The nominal a_d are enclosed by the verified natural scales. Since Σδ_d=0, Cauchy–Schwarz after subtracting the mean gives an absolute tr(RE) bound. The remainder introduced by V² may be bounded by max|v_i²−1|·Σa_d|δ_d|. Alternatively, maximize the positive and negative interval row costs directly over the existing exact-energy used-label assignment graph.

The two raw squared sector norms also sum exactly to ‖E‖²_F. For fixed k_even,k_odd, the sharper cost maximizes A√x+B√(1−x), with A and B the two sector rank factors and x the even fraction, over its separately certified interval. Its maximum occurs at the point in that interval nearest A²/(A²+B²), with the zero case treated separately. This avoids charging both independent Frobenius upper endpoints simultaneously.
