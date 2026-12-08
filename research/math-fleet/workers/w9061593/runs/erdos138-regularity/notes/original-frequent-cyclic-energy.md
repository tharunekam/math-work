# Original Fourier mass on many genuine zero-extended cyclic windows

Fix n≥1 horizontal coordinates, m=n+1, W=2L, K=mW, and a new modulus p'≥K. Suppose the actual mean over the selected common-step frequency box of the squared Fourier amplitude of the original n-fold multiplicative derivative is at least β>0. The polynomial family provided by the genuine polarization identity is independent of every endpoint. Reflection chooses one fixed original vertex mask v and a set V of translates such that

    (β/4^n)p ≤ 2·2^m |V|.

At each t∈V write g_t(j) for the selected original translate, offset and polynomial twist evaluated at the original residue t+offset+qj, including its signed conjugation. Extend g_t by zero for integer indices j≥K in the new cyclic group. For each of the 2m true endpoints the normalized window is [0,W). Every cube vertex selects m of them and their sum is strictly less than mW. The map from Fin W to new residues of value <W is an equivalence and preserves all vertex evaluations. This works independently of wrap in the *old* group. The existing coefficient-one cutoff removal then proves the ordinary unrestricted normalized energy bound

    U_m(g_t)^(2^m) ≥ ((W/p')^(2m) · β/(2·4^n))^(2^m).

The theorem original_frequent_ordinary_energy uses the same modulus p' and polynomial list for every t. Its premise is the genuine squared original Fourier average, with no assumed localization or auxiliary box witness. The direct finite arithmetic replay uses signed Gaussian-unit or zero signals from polynomial twists on old primes, counts every signed vertex over fifteen windows of dimensions two, three, and four, and independently evaluates the complete cyclic Gowers energy in the new host. Every lower bound held strictly, including all 14,128 tested old-host wraps. The native Lean and axiom verdict is pending.
