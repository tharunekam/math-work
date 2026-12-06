# An infinite twisted four-input family at Pell heights

Let h be any positive odd solution of z²−8h²=1 and put K=(h+1)/2, N=2h+1. Define the bilateral integer recurrence p₀=1, p₁=4h, pⱼ₊₂=2Npⱼ₊₁−pⱼ. Write qⱼ=pⱼ₊₁−Npⱼ. For j≥1 set

$$X_j=Kp_j²−1,\quad w_j=Kp_jp_{j+1}−N,\quad C_j=(p_j+p_{j+1})²−8=1+8h+8w_j.$$

On (1,8h,Cⱼ), the positive integers h,Xⱼ,Xⱼ₊₁ have square cubic values. When h|(j−2)(j+1), the additional positive integer Rⱼ=wⱼ/h is a fourth distinct input. In particular j=2+kh works for every k≥0.

The determinant-one recurrence on (p,q) is p′=Np+q, q′=4h(h+1)p+Nq. Its invariant is q²−4h(h+1)p²=1−8h. Therefore 1+8hXⱼ=qⱼ² and 1+Xⱼ=Kpⱼ². The invariant also gives wⱼ²−XⱼXⱼ₊₁=K and Cⱼ=(Xⱼ+Xⱼ₊₁+2wⱼ)/K. Thus the square root of the cubic at Xᵢ, for i=j,j+1, is ±pᵢqᵢ(wⱼ+Xᵢ). The cubic at h has square root z[(N+1)qⱼ+8hKpⱼ]/2, by direct expansion. At Rⱼ the regular identity 1+CⱼRⱼ=(1+Rⱼ)(1+8hRⱼ) gives the integer square. Modulo h, pⱼ≡1−j, so 2wⱼ≡(j−2)(j+1). The oddness of h proves the stated condition in both directions. For j≥1, pⱼ₊₁≥Npⱼ>pⱼ≥4h. These inequalities in the displayed formulas give h<Xⱼ<Rⱼ<Xⱼ₊₁ when Rⱼ is integral.

The Pell heights include 1,35,1189,40391 and continue indefinitely, as the odd powers of 3+√8. The h=1 slice belongs to the established individually-square (1,8) family. An infinite subsequence of heights congruent to 35 modulo 10 has K≡3 mod5, so the first factors at both adjacent inputs genuinely have nonsquare class. Such a subsequence exists by periodicity of the invertible Pell recurrence modulo 10. For example h=35,j=2 produces (1,280,8080130298241) with h=35, X₂=7113143537, R₂=28857608207 and X₃=143415199650311. This gives four explicit inputs. Finding a fifth or sixth requires a further construction or a special parameter.

The companion verifier recovers all bounded models from the signed recurrence and tests all four products by integer square root. It omits h=1 in the finite census to avoid repeating that known specialization.

The finite census covers all 78 odd Pell heights above one with at most 120 digits, and all signed indices producing C≤10^1200. It returns 139 models with four distinct positive marks. All 2,332,033,024 pairs consisting of one such model and an input 1 through 16,777,216 were screened, and 430 modular survivors faced the integer tests or the previously verified positive controls. No fifth input occurred in this interval. Run `node verify-twisted-eight.mjs` to reproduce the counts.
