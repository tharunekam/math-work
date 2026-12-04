# Inverting all three pair-sum equations on a fixed shape

For the infinite (A,49A+3,196A+13) family, its prospective fourth pair-derived input 16 requires 1+16(196A+13)=3136A+209 square. This is 6 modulo 7 for every A, so the particular fourth input is impossible. The other three are preserved by the proved recurrence. This congruence says nothing about additional inputs outside the construction.

The completed pilot chose M∈{1,2} and all ordered-by-size triples of distinct nonzero signed integers K_i with |K_i|≤28, gcd(K_1,K_2,K_3)=1, and positive pair sums m_i=(ΣK_j−K_i)/M. For M=2 the K_i are all odd. Only triples consistent with D'≡MK_i mod K_i² are included. These conditions specify the scope, including the primitive-shape restriction. The Chinese remainder theorem gives D'=D0+Ln, n≥0, beginning at the least representative giving every coefficient at least 1. The three remaining exact square conditions are

    y_i²=s_i n+b_i,
    s_i=m_i L/K_i²,   b_i=1+m_i(D0−MK_i)/K_i².

There were 3,080 such shapes. Testing the moduli listed in shape_pell.py removed 3,074 for every D'. The other six shapes were fully checked for D'≤10⁶⁰ by the following generalized Pell method. For a pair i,j write p=s_i/g, q=s_j/g, g=gcd(s_i,s_j), and H=q b_i−p b_j. Exchange the pair to make H positive. With p=p_f p_s² and q=q_f q_s² using squarefree parts, the equation is

    U²−p_f q_f V²=q_f H,
    U=q_f q_s y_i,    V=p_s y_j.

The right side may be nonsquare. Every gcd l=gcd(U,V) has l² dividing the norm N=q_f H. For fixed l, u=U/l, v=V/l are coprime and v is invertible modulo M0=N/l². Enumerate all modular square roots j of Delta=p_f q_f modulo M0. Then p0=(u−jv)/M0 is integral and coprime to v. Its ratio p0/v approximates (√Delta−j)/M0 with positive absolute error 1/[v(u+√Delta v)]<1/(2v²) for nonsquare Delta. The convergents up to the denominator bound therefore contain all positive solutions. Square Delta is handled by ordinary factorization. The remaining divisibilities, third square and original four ordinates are independently checked. The estimate of the stream population is the exact product of sums of prime-power root counts for the trial pair; all six selected trials met the 2,000-stream budget.

The six retained cases contributed 338 positive norm records in total. They produced no four-input example. The shape (−1,22,26) with M=1 had zero possible root streams, giving a norm obstruction at every height. The other five cases carry the stated finite-height conclusion. The two (3,11,21) rows are separate integral- and half-label parametrizations. Re-run `python shape_pell.py 28 60 2000` for the complete 3,080-row receipt; shape-summary.json contains the obstruction histogram and all six terminal records. The module uses the precise CRT and modular root helpers from this packet and its sibling mixed-pell-quartic directory. Run `python shape_controls.py` to reproduce 840 brute-force norm comparisons and the positive two-mark control through one million values of n, including the (5,248,993) seed at n=4.

One genuinely untested obligation is an all-height determination of integral points for the M=1 shape (−4,12,23). Its exact simultaneous equations are y₁²=166635n+42876, y₂²=10051n+2585 and y₃²=1152n+297 with n≥0. Here D'=19596+76176n, and the projected Pell equation has Delta=665, norm 7011. A complete descent or certified integral-point computation on the intersection of quadrics could settle all larger n. No assertion of local solubility at every prime is made. Even a four-input hit on this shape would still require two other positive inputs to solve MO 511399.
