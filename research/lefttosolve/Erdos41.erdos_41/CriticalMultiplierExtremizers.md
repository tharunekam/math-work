# Critical-diameter realizations of the exact extremal multiplier profiles

For every spectrum in the list in ExtremalNativeMultiplierSpectra.md (commit 5f167f790bf875931d0f6743db5fac51d6a2d10d), every integer stride M≥1 and every sufficiently large K, there is an ordinary integer B₃ row with exactly that spectrum on M[1,K], at least K−3 sites and diameter O(K³+MK). Thus every exact equality type occurs within cubic physical diameter for M≤K², including the types with a mandatory Schur triangle. The earlier ShortProgressionGapUniversality.md gives the sum-free cases and the two-sheet finite-field construction used below.

## Controlling the actual four-term discrepancies of the donor

Let D⊂[1,K] be sum-free and nonempty. Use the parameters ±s, s∈D. Let L=K, take a prime 3L<p≤O(L) with p>3, and put B=4p. For 1≤s≤L define

    F(s)=[s⁴]ₚ+B[s²]ₚ,     e(s)=(L+s) mod 2,     U(s)=4F(s)+e(s),
    q(y)=(L+y+e(|y|))/2,   a(y)=T U(|y|)+M q(y).

Here brackets are least nonnegative residues. Fix a positive inspection bound H≥K, and choose a positive T coprime to M exceeding 3(L+1) and H+2(L+1), with T=O(H+√M). Two distinct Bertrand primes above max(H+2L+3,3L+4,⌈√M⌉) offer a choice since both cannot divide M. The donor P={a(y)} has 2|D| sites and diameter O((H+√M)K²+MK).

For ordinary B₃, equal triple sums have equal q-sums by reduction modulo T. The U-sums therefore agree, and separation of their two digits recovers the sum of e and the field moments of degrees two and four. The q and e sums recover the same first parameter moment. This moment is nonzero in the prime field: a signed sum of three positive labels from D cannot vanish by sum-freeness, and its absolute integer value is ≤3K<p. Newton's identities applied to e₁,e₂,e₃ now recover the triple, as the coefficient of e₃ in the fourth power sum is 4e₁. All signed parameters in [−K,K] are distinct modulo p. This also verifies injectivity of individual sites.

The exact following two identities hold in the inspected integer window. Write D₀={0}∪D∪(−D) and write tP for the t-fold sumset with repetitions.

    {j∈[−H,H] : Mj∈P−P}   = D₀∩[−H,H],
    {j∈[−H,H] : Mj∈2P−2P} = (D₀+D₀)∩[−H,H].

For the upper inclusions write the discrepancy between equal-length one- or two-term sums as T ΔU+M Δq=M j. Then ΔU is a multiple of M and |j−Δq|≤H+2(L+1)<T. Hence ΔU=0. Equality of the U-sums recovers equal sums of the second and fourth powers modulo p. In the two-term case these are the first two power sums of the two squared absolute parameters and so identify the unordered pair of their squares. Distinct magnitudes between 1 and K have distinct squares modulo p. In the one-term case the second moment suffices. Consequently the two lists of magnitudes agree after reordering, and each matched parameter either stays on the same sheet or switches by exactly ±s in the q-coordinate. For the converse every ±s is an actual opposite-sheet difference and 0 is available. Two such switches can be taken independently, with repetition.

## Joining the single required triangle

At an extremum with just one Schur relation a+b=c, let D=S∖{a,b,c}, where S is the whole specified multiplier profile. Here a,b∈[L₀−1,L₀+2], L₀=floor(K/2), a≠b, and c≤K. The retained donor labels D are sum-free and |D|=ceil(K/2)−3. Use the preceding construction with H=4K. Let Q={0,Ma,Mc}. This three-site row is B₃ because a+b>3gcd(a,b). Set A=Q∪(C+P), with C large enough to separate old and new counts in any equality of triple sums and all cross differences >MK. One may first translate P to have minimum zero and then choose C=10(diam(P)+MK+1). The diameter remains O(K³+MK), since K²√M≤(K³+MK)/2.

Check the two possible mixed equal-count collisions. Two donor sites and one Q site on each side would require a nonzero element of {±a,±b,±c} in D₀+D₀. Each is disjoint from D. A sum or difference of two D labels equal to one of them would constitute a second Schur relation in S, and a doubled D label is forbidden as well. Thus the four-term identity excludes this case. One donor site and two Q sites on each side require a native donor multiplier in the positive differences of 2Q/M, which are
    a,b,|a−b|,c,2a,2b,2c,2a+b,a+2b.
These are all ≤4K. The first, second and fourth belong only to Q; |a−b| is below the smallest member of S; 2a and 2b are absent or exceed K; the remaining terms exceed K. The one-term identity excludes all of them. Zero discrepancies cancel within the separate B₂ rows. Therefore A is ordinary B₃ and realizes precisely S in the inspected gap window, with 2ceil(K/2)−3 sites. When S is sum-free use just P on D=S, giving 2ceil(K/2) sites and the same diameter bound.

The two donor identities apply in particular when an entire interval of four-term displacements has to be excluded before adding an independent finite component. They describe the actual signed spectrum of one explicit critical donor; a common all-rank cubic bound on successive extensions does not follow.