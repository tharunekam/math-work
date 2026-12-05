# Deciding rational accumulation ratios of the decimal difference map

For every specified rational r=P/Q≥0 (in lowest terms with Q>0) there is a finite decision procedure for the existence of positive integers m→∞ with D(m)/m→r. The same decision procedure applies when the inputs m must be triangular. A positive result returns an explicitly eventually periodic decimal digit word. It decides an asymptotic necessary condition on the registered finite-witness reduction for A087597.

## Criterion

A state is (b,K), where b is the last digit of a positive input prefix x and K=QD(x)−Px. Retain only −Q≤K≤P. A one-digit input b∈{1,…,9} starts at (b,−Pb) if it satisfies this bound. After appending a∈{0,…,9} the state changes to

    (a, 10K + Q|b−a| − Pa).

**Theorem.** The rational r is an accumulation ratio if and only if some directed cycle is reachable from an initial state in this finite graph. An infinite path gives successive prefixes x with |QD(x)−Px| bounded independently of length. Their ratio tends to P/Q. Conversely, suppose ratios from unbounded integers converge to r. By successive passage to infinite subsequences one can fix every leading digit in turn, giving an infinite word. For a fixed prefix x of that word and a subsequence of its completions, normalize input and output by ten to the number of appended places. The resulting numbers have the form x+u and D(x)+v for u,v∈[0,1]. By compactness take convergent tails (U,V). Then (D(x)+V)/(x+U)=r, so K=PU−QV lies in [−Q,P]. Each prefix of the infinite word is thus a retained state. The finite graph contains a reachable cycle. Repeating any such cycle supplies an eventually periodic witness; its limiting ratio equals r by the bounded-state implication.

Each prescribed leading positive h-digit prefix x occurs in an actual triangular integer between x·10^(h+1) inclusive and (x+1)·10^(h+1) exclusive, by the gap argument in SHARP_GAP.md. Arbitrary suffixes perturb each normalized input and output value of the prefix by at most one, hence perturb their ratio by O(1/x). Taking increasingly long prefixes from a witness proves the triangular-input claim. No triangularity of the output follows from this lifting.

## Universal maximum

The largest accumulation ratio is 33/70, approached by the input word beginning with 1 followed by recurring 90. For the upper bound use the ten integer weights in SHARP_GAP.md with P=33, Q=70. The companion program checks that every initial digit b satisfies −110Pb+W(b)≤0, that W is positive, and that all 100 append inequalities hold. Thus all finite input ratios are strictly below 33/70. The indicated word attains the limiting ratio (9/10)/(1+10/11)=33/70.

## Consequence for the official block construction

In reductions/oeis-a087597.R1.lean the proposed H2 indices are i+di·sₖ and j+dj·sₖ for an unbounded geometric sum sₖ, with increments di,dj positive. The proven block law extends any certified three samples to all k. Therefore D(mₖ)/mₖ tends to (dj/di)². A rejected rational slope rules out that increment ratio for every possible block, length, and prefix.

The exact graph census covers every reduced 0<dj/di<1 with denominator at most 100. Of 3,043 fractions, 954 squares exceed the universal maximum and 1,654 more have acyclic reachable graphs. The remaining 435 have individually verified periodic witnesses for their limiting slopes, which is only the leading-coefficient condition in H2. Ratios ≥1 are ruled out by the same maximum. For example, increments in ratio 1/2 or 1/3 cannot work, while 1/5 passes: there is an input with prefix 325 followed by repetitions of 5325 and limiting output/input ratio 1/25. Confirming a full H2 certificate would also require both exact triangular values and their prescribed changes at the three finite sample points.

The program uses exact integer transitions, removes sources to detect cycles, and reconstructs a reachable cycle after every positive result. It independently evaluates each returned periodic ratio as a rational number from the digits. The complete counts and low-denominator witnesses are in slope_census.txt. Reproduce with `python ratio_graph.py --census 100`.
