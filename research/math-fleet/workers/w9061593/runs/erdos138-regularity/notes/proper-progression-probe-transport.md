# Unknown proper progression geometry also gives transport at large spectral ratios

A second direct route handles genuine imperfect marked rows whose Fourier ratio S₆S₂₄/S₁₆² can grow exponentially in local rank. Each direction can have its own unknown progression generators. They are never selected as transverse frequencies. The argument first finds a low-rank Bohr set from the true common-probe physical spectra, then uses unique proper digit representations to turn that Bohr set into sufficiently small displacements for each particular row.

Use any positive-density family of all-origin directions with cap-one marginals m_h of mean α_h≥α and relative balanced-eight defect η≤2^−43. For every row assume that a translate of a generalized progression

  P={Σ_i t_i a_i:0≤t_i<L_i},    L_i≥2,

supports at least 1−1/(1024M) of the physical m_h mass, where M is the ordinary sampling count of 33191b5 at lower density α. Write l_i=L_i−1 and require the concrete properness condition that Σ_i c_i a_i=0 with all |c_i|≤6l_i implies all c_i=0. Suppose the original unfiltered m_h satisfies ‖m_h(·+a_i)−m_h‖₁ ≤ α_h B_i/l_i and Σ_i B_i≤B uniformly. For a constant multiple of 1_P, B_i=2 works; more general positive digit profiles may be used. No rule for the marks inside the progression is assumed apart from the actual relative eight-law.

Apply 33191b5 to raw m_h and the underlying core m_h times the indicator of its progression translate. One physical tuple U, common to a positive-density subfamily, gives Y_h(x)=Π_i m_h(x+u_i) and a low-rank Λ_h ⊂ {|Ŷ_h|≥α^M/16}. The region B(Λ_h,r) of radius r=α/(16 max(1,|Λ_h|)) lies in (S−S)−(S−S) for the support S of the core. Consequently it lies in 2P−2P. Neither the unknown transverse behavior of a_i nor the dimension of a single shared progression enters this extraction.

Take an integer J≥max(1,32B/(ηα)). For d∈B(Λ_h,r/J), every jd with 0≤j≤J lies in B(Λ_h,r) since |χ(jd)−1|≤j|χ(d)−1|. Choose coordinates v_j of jd in 2P−2P, each |v_{j,i}|≤2l_i. Then v₀=0, and v_{j+1}=v_j+v₁: their difference represents zero with every coordinate of magnitude at most 6l_i. Thus v_J=Jv₁ and |v_{1,i}|≤2l_i/J. The required degree of properness is independent of J, even when J is much larger than all side lengths. Translation invariance and telescoping the physical L¹ distance give

  ‖Δ_d m_h‖₁ ≤ Σ_i |v_{1,i}| ‖Δ_{a_i}m_h‖₁ ≤ 2α_h B/J.

For w=m_h*m_h*ṽm_h*ṽm_h/α_h³, Young's inequality gives ‖Δ_d w‖∞≤‖Δ_d m_h‖₁/α_h since every factor has L¹ norm α_h and L∞ norm at most one. Hence ‖Δ_d w‖∞≤ηα_h/16 throughout B(Λ_h,r/J). The genuine imperfect-mark endpoint theorem 9cef074 now gives a local additive output function on a regular shrink, agreeing with all available differences on an actual marked piece of relative mass at least α_h/4. This pays only log J in the log-radius bound. The true generators all belong to the unfiltered shared-product spectra, so the joint graph property in both transverse sidelengths is preserved.

Under the stated properness, rank itself has the bound 3^rank |P|≤p: the box [−3l_i,3l_i] is injective (differences stay within 6l_i), and its cardinality is Π_i(6L_i−5)≥3^rank Π_i L_i. Also |P|/p≥(1−1/(1024M))α_h. Thus for sharp uniform progressions B=2 rank costs only logarithmically in 1/α. The result does not require these varying progressions to have a common physical basis. It gives structured Bohr generators plus marked agreement, but the eventual simultaneous multi-direction trilinear reconstruction is still a further obligation.

The geometric test really covers large-R instances. Take proper rank-d boxes of side L=8 and radix 128 with no twelvefold carries or modular wrap. Let E_k be the integer squared-multiplicity sum of the k-fold additive convolution of [0,L). Then S_{2k}=p(E_k/L^{2k})^d and the actual ratio is

  R=[E₃ E₁₂ L²/E₈²]^d.

The bracket exceeds 5/4. Choosing a prime comparable to 128^d (Bertrand) makes log(1/α)=Θ(d), so the ratio eventually exceeds every fixed polynomial in log(1/α). Nevertheless the preceding proof still applies with B=2d. The exact replay gives integer parts R=139, 664885420 and 5002511552454226360188 at ranks 18,74 and 182, with weighted binary density costs 73,299 and 733 in three explicit prime fields. It checks 119,103 entire bounded-kernel vectors, 1,170 admissible finite walks and 1,028 genuinely mixed-coordinate variation tests in lower dimensions. The Lean file proves the bounded vector unfolding for every finite walk with arbitrary coordinate index type and target additive commutative group.
