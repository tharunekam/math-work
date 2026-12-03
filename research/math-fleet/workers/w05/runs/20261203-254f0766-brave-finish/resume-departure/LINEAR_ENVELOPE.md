# An explicit finite range for a linear height envelope

This paper argument gives a transition theorem. It does not exclude all states in the finite remaining range. Write B=2^k and let A=B+r be the first nonbinary coin in a system satisfying the root assumptions. A state (N,Q,h) means Q is an available dyadic step with Q|B, N≥A, and f(N+tQ)≤h for every t≥0. Put s=log₂(B/Q). Use RANK_STEP.md, LOCAL_DESCENT.md, and the positive-difference multiplicity bound two; the rank-step statement has also passed a hosted Lean check in this project.

**Conclusion.** From any state with s≥8192, h≤floor(3s/10), and N≤2A−B/1000, one obtains a state with 1≤s'<8192 and h'≤floor(3s'/10). Its start is at most N+B/1000. In fact all advances and inspected widths in the proof together cost less than B/1000. Heights one and two cannot occur in the unbounded-gap system, so a nonvacuous endpoint has h'≥3. Forbidding every endpoint with a uniform remaining supply of room would forbid every such starting state. The present theorem does not supply that finite corridor.

## Local counting with the high part fixed

Let m≤s, D=2^m, and inspect D grid sites N,...,N+(D−1)Q within [A,2A). Treat any optimum with a nonbinary center and a power below Q by the fractional transfer of LOCAL_DESCENT. Otherwise every nonbinary center C participating in the test satisfies C≡N mod Q. A contributing normalized binary residual (n−C)/Q has s positions below B/Q, together with an optional B/Q. Fix its high part P, using the positions ≥D, and let a be the number of terms in P. All centers contributing to this class lie in [N/Q−P−(D−1), N/Q+D−1−P] in the lattice C/Q (an affine integer lattice suffices). Each center realizes at most V(m,h−1−a) residuals of the class, V(j,p)=Σ_{i≤p} binom(j,i), zero for p<0.

Choose a family F of r-element masks in the m lower positions. For a given P add every F-mask to every participating center in its class. The resulting totals lie in fewer than 3D consecutive grid positions. If no target has 128 different masks, then K_P|F|≤127·3D, since equal masks at a target determine equal centers. The sum of V(m,h−1−a) over P is at most 2V(s,h−1), by splitting on the optional B and binomial convolution. The resulting total nonbinary coverage is at most 762 D V(s,h−1)/|F|. Binary-only payments on the same D-point grid have a fixed remainder below Q, and the high part after dividing by DQ varies over at most two values. Each low residual below DQ is a mask in the m positions plus that fixed remainder. Thus they cover at most 2V(m,h) sites. This remains valid if an actual 2B is used since it only changes the high part; any optimum compacts repeated powers below B by carrying. In particular if 2V(m,h)≤D/2 and |F|>1524V(s,h−1), then a target with at least 128 distinct masks exists. Every participating center is a genuine denomination at or above A. Each fake target is ≤N+(2D−2)Q.

## A uniform explicit shell for all s≥8192

Set b=ceil(3 log₂ s), m=s−b, D=2^m, and λ=h/s≤.30. One has b/s≤40/8192<.0049 (use b≤3 log₂s+1, with the ratio decreasing), so m>.995s. Also DQ≤B/s³ and D≥2^s/(2s³). Use natural logarithms and H(x)=−x log x−(1−x)log(1−x). The standard entropy bounds are V(j,p)≤exp(jH(p/j)) for 0≤p≤j/2 and binom(j,p)≥exp(jH(p/j))/(j+1).

Binary-only occupancy 2V(m,h)≤D/2 follows from h/m<.302 and H(.302)<.614: m(log 2−.614)>log 4. If λ≤.10, the old whole-interval bound K≤4·2^(s/2)+1 gives total coverage at most 4V(s,h)+2K V(s,h−1)≤14·2^(s/2)exp(sH(.10)). This is <2^s/(2s³) for s≥8192, since H(.10)<.326, (log 2)/2−.326>.020 and .020 s>3log s+log 28 there (the difference is increasing). Thus a fractional transfer or an immediate contradiction occurs in the sparse case.

For .10≤λ≤.18 use δ=.009, and for .18<λ≤.30 use δ=.023. Put R=ceil((λ+δ)s), d=floor(3s/4), n=d−b, z=s−d, u=floor(λn). Reserve the b most significant positions empty. Choose u of the next n positions and R−u of the last z. Keep middle words whose every prefix of length i has at most ui/n ones. Starting after a maximum of centered partial sums gives one such rotation per cyclic orbit, so the family F has size at least binom(n,u)binom(z,R−u)/s. Each initial prefix of length l≤d of any F-word has weight at most λl≤.30l. Every mask uses only the low m positions.

Here y=(R−u)/z≤λ+4δ+4(λb+2)/s. For the lower band y<.225; for the upper y<.40 (at the upper endpoint use b/s≤40/8192). Also y≥λ. On the respective integration intervals H'(t)≥1.2 and H'(t)>.40, giving z[H(y)−H(λ)]≥δs·1.2 or >δs·.40, since z(y−λ)≥δs. Both gains are ≥.0092s. As u/n≥.099, nH(u/n)≥nH(λ)−3 by the mean value estimate and H'(.099)<3. Hence

    log(|F|/V(s,h−1)) ≥ .0092s−3−b log 2−3 log(s+1)
                        ≥ .0092s−4−6 log(s+1) > log 1524.

The final inequality holds at s=8192 and its left side increases thereafter. The local counting result supplies 128 distinct masks at a common target. Cauchy–Schwarz gives a pair with intersection at least R²/s−(R−R²/s)/127. With x=R/s, the uncanceled number of digits is at most (128/127)x(1−x)s. In particular it is <.221s because x≤.323+1/8192; it is also ≤h−1. For the latter, in the lower band x≥.109, x≤.1892, so

    λ−(128/127)x(1−x) = x²−(x−λ)−x(1−x)/127
      ≥ .109²−(.009+1/8192)−.1892/127 > .001.

In the upper band the same difference is ≥.203²−(.023+1/8192)−.324/127>.015. Since s≥8192 these positive margins exceed one digit.

Cancel the common digits. The distinct centers ensure at least one remaining candidate fails optimality. Delete least digits from this candidate to the last failure; RANK_STEP returns a ray with fixed center C, height h'≤the number of uncanceled digits, and step Q' whose normalized dimension l=log₂(B/Q') indexes the least surviving bit, reading positions from most significant. If l≤d, all surviving digits lie in an initial prefix of length l, giving h'≤.30l. If l>d, then .30l>.225s>.221s≥h'. This is a strict height drop and the new start is at most N+2B/s³.

In a fractional transfer let s'=log₂(B/Q'). The scale identity from LOCAL_DESCENT gives s'−h'≥s−h+1 and h'≤h. It preserves h'≤.30s': if s'≥s this is immediate, while for s'<s one has h'≤h−(s−s')−1. If equality of heights occurs, the raw step Q' is smaller. Its new start costs at most B(s^(−3)+2^(−.7s)). Under either transfer, a nonbinary fixed center remains, ensuring N'≥A.

An iteration strictly decreases the lexicographic pair (h,log₂ Q). For fixed s it visits at most s distinct heights. Charge each large stage B(2/s³+2^(−.7s)), covering every tested point and the ensuing transfer. Its total is at most B Σ_{s≥8192}(2/s²+s2^(−.7s))<B/1000, by integral comparison and a geometric series. Thus iterating while s≥8192 is legitimate and a finite small state must be reached. No height-≤.30s corridor at the unresolved finite dimensions is inferred merely from this reduction.
