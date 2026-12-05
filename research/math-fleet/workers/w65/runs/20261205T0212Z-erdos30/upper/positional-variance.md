# Exact positional variance of actual perfect difference sets

Let integer marks satisfy 0≤a₀<⋯<a_{K−1}<M. For a slope s, write σ(s) for the minimum over u of the root mean square of aᵢ−u−si. This is the standard deviation, for uniform i, of aᵢ−si.

## Ordinary differences determine the variance at periodic slope

For Dᵢⱼ=aⱼ−aᵢ, i<j, one has the exact identity

    K² σ(M/K)² = M²(K²−1)/12 − ∑_{i<j} Dᵢⱼ(M−Dᵢⱼ).                (1)

Indeed K² Var(a)=∑Dᵢⱼ², Var(i)=(K²−1)/12 and 2K Cov(a,i)=∑Dᵢⱼ. The last equality follows by collecting the coefficient 2i−K+1 of aᵢ. Substitution into the variance of aᵢ−(M/K)i proves (1). In particular the result is unchanged by cutting and rotating the same cyclic set, since x(M−x) is invariant under x↦M−x.

Take M=K(K−1)+1 and suppose the marks form an integer Sidon set. An antipodal class with small representative d contributes d(M−d) once for each of its positive difference labels. Therefore

    K² σ(M/K)² = M(K−1)³/12
                   − ∑_{d doubled} d(M−d) + ∑_{d omitted} d(M−d).  (2)

Here the all-singleton baseline follows from ∑_{d=1}^{M−1} d(M−d)=M(M²−1)/6 and from K²−M−1=K−2. In the perfect case there are no correction terms. For r doubled and r omitted classes, (2) gives

    |σ(M/K)² − M(K−1)³/(12K²)| ≤ r M²/(4K²).

Thus σ(M/K)=(1/√12+o(1))K^(3/2) whenever r=o(K). Conversely a configuration with σ(M/K)=o(K^(3/2)) must have r≥(1/3−o(1))K.

## Actual dense rulers with large chord-slope variance

For every prime power q≥2 take the Singer cyclic difference set of K=q+1 marks, M=q²+q+1. Formula (2) gives the same exact σ(M/K)²=M(K−1)³/(12K²) at every cut.

The K cyclic gap lengths are distinct positive integers of sum M. Some gap G lies in [K/4,4K]. There are fewer than K/4 distinct positive integers below K/4, and fewer than K/4 gaps can exceed 4K since M<K². Cut across such a gap. Its marks have actual diameter N=M−G and chord slope λ=N/(K−1). The reverse triangle inequality for the centered Euclidean norm gives

    |σ(λ)−σ(M/K)| ≤ |λ−M/K| √((K²−1)/12)
                     = |M−KG|/[K(K−1)] · √((K²−1)/12) = O(K).

Consequently this family of genuine dense integer Sidon rulers satisfies

    σ(λ) = (1/√12+o(1)) K^(3/2),      K−√N = Θ(1)>0.

The same construction can require typical boundary costs at any fixed finite list of scales h. Number the K cuts by gaps cyclically. For the cut c the endpoint loss in the existing W65 transport notation is

    J_h(c)=∑_{j=1}^{h−1} binom(h−j+1,2)(g_{c+j}+g_{c−j}).

At each cyclic offset the average gap is M/K. Hence the exact mean of J_h(c) is (M/K)h(h²−1)/3. If m≥1 scales are specified, Markov's inequality and a union bound show that fewer than K/4 cuts exceed 4m times this mean at one of the scales (a zero mean imposes no bad cuts). A cut with G∈[K/4,4K] remains. This gives actual examples having the stated large positional variance and boundary loss at most a fixed multiple of its natural size on all specified scales.

A blanket upper estimate σ=o(K^(5/4)) on dense positive-surplus rulers is therefore false, even with these bounds on the boundary losses. For this example K−N/(K−1)=O(1). It cannot refute an estimate conditioned on K−N/(K−1) of order √K. The surviving issue is to control fluctuations specifically in that hypothetical surplus regime, or to derive a contradiction using their distribution across lags. A global positional RMS cap justified only by density, distinctness, or the stated boundary controls cannot supply it.
