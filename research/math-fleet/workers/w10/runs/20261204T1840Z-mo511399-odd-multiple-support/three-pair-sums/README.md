# Four candidate inputs from one square anchor

This construction produces an explicit infinite three-input family for MathOverflow 511399. It also recovers three of the five known inputs on (1,2,53) directly. None of the checked new models gives six.

## An infinite three-input example

Start (j,s)=(61,4) and apply

    (j,s) ↦ (51841j+245·3312s, 3312j+51841s).

The multiplier has norm one in Q(√245), so j²−245s²=−199 and s≡1 modulo 3 persist. Each iterate gives a larger positive A=(s²−1)/3. The primitive coefficients are (A,49A+3,196A+13), since any common divisor divides both 3 and 13. The distinct positive inputs and integer square roots are

| x | Square root |
| --- | --- |
| 3 | 2s(147A+10) |
| 15 | 14j(15A+1) |
| 784A+56 | (28A+1)(196A+13)(392A+27) |

At the first input the last two factors have square ratio 4 and the first is s². At the second the first and third have square ratio 196 and the middle is j²=735A+46. At the third all three factors are squares. For the first model (5,248,993), the respective integer square roots are 5960, 64904 and 278205831. This individual three-input model was previously present in the fleet's 767-model finite search; the recurrence proves the assertion for infinitely many varying primitive coefficient triples. No literature-priority claim is made.

## The four-input construction

At a positive marked input X whose three individual factors are squares, set D=X/4. Each positive integer coefficient a_i has two signed rational labels k satisfying a_i k²+k=D. Thus k⁺=(√(1+a_iX)−1)/(2a_i)>0 and k⁻=−(√(1+a_iX)+1)/(2a_i)<0. Conversely any rational k_i giving a_i=(D−k_i)/k_i² a positive integer supplies the regular anchor X=4D. For a positive integral pair sum x=k_i+k_j, the corresponding two factors have common numerator D(k_i+k_j)−k_i k_j and square denominators k_i²,k_j². This marks x exactly when the singleton 1+a_l x is square, or equivalently when k_l²+x(D−k_l) is a rational square.

At any anchor, a distinct coefficient pair can supply at most one positive integer pair sum even when the signs are chosen independently. If a_i<a_j, then k_i⁺>k_j⁺ and −k_i⁻>k_i⁺, so only k_i⁺+k_j⁺ or k_i⁺+k_j⁻ can be positive. Their difference is √(1+a_jX)/a_j, nonintegral since a_j>1 and the numerator is coprime to a_j. Hence three pair marks plus the anchor give at most four inputs from this particular identity.

If all three pair marks are positive integers on a primitive coefficient triple, a consistent set of three labels realizes them, and their reduced denominators are all 1 or all 2. To see this, if every vertex used opposite signs on its two adjacent pair sums, the sum of those three positive inputs would equal Σ(k_i⁺+k_i⁻)=−Σ1/a_i<0. Thus one vertex uses the same label twice, and these two edges select three labels with a common reduced denominator s. For k_i=r_i/s in lowest terms the identity 4a_i r_i²=Xs²−4r_i s implies s divides 4 gcd(a_i)=4. At s=4 each odd numerator forces 4|a_i, impossible on a primitive triple.

On the remaining edge, replacing both chosen labels by their conjugates cannot give an integer. For integral labels the reduced denominator of the other label −1/a_i−k_i equals a_i. For half-integral odd labels its reduced denominator equals 2a_i if a_i is odd, a_i if 4|a_i, and a_i/2 otherwise. These prescriptions are injective on positive integers, so the two denominators differ. Replacing only one label while retaining the same denominator requires a_i=1. As the smallest coefficient, its negative label has greater magnitude than any other positive label, hence cannot appear on a positive pair sum. The original three labels are therefore consistent.

The parametrization yielding the displayed infinite family takes (k_1,k_2,k_3)=(14,2,1), D=196A+14. The optional pair sums are 3,15,16. The first two reduce to s²=3A+1 and j²=735A+46. The remaining 16 would further require 3136A+209 square.

For a different dense two-mark calibration, every positive even W≡±1 mod 27 gives t=(W²−1)/27≡1 mod 4, slopes ((t−1)/4,t,(9t−1)/4), and the two preceding mixed-Pell input identities at 3 and 36t−12. The integrality of z=√t is unnecessary for those two explicit identities. The 43 further W from 28 through 1200 yielded only the known two for x≤10¹⁰⁰ using the same exact Pell projection as the sibling mixed-pell-quartic packet.

## Exact finite tests

For denominator M=1 or 2 write K_i=Mk_i, D'=M²D. Integer coefficients require D'≡M K_i mod K_i² with D'−M K_i≥K_i². For M=2 each K_i is odd. The program enumerates all signed labels satisfying these conditions at 1≤D'≤5,000,000 via arithmetic progressions. It tests each singleton numerator by an exact integer square root. The two strata contained 20,782,912 and 3,299,406 raw distinct-coefficient triples respectively. There were 93 raw records with at least two marked pair sums, 55 distinct primitive models, and zero records with three pair sums. The normalized mark union was exactly three on every one of the 55. Eight models already occurred in the preceding 767/inverse105/published/generalized-four tables at research commit 9d5189ed44b9f253aad8357b15bcaef7de1d9dfe. The other 47 were completely checked through x≤10¹⁰⁰ by the available generic CRT/Pell procedure. All 47 had exactly their three known marks.

The independent rational-label program loops over X≤50000. An integral positive pair sum m has at least one k_i⁺≥1/2, implying 2≤r_i=√(1+a_iX)≤X−1. Enumerate every root of r_i²≡1 mod X in this interval, then each integer m≤√X (positive labels are <√X/2), and recover k_j=m−X/[2(r_i+1)] and a_j exactly. Joining two distinct edges that share a coefficient enumerates every three-input outcome of the construction because there is at most one positive integral mark per pair. There were 111,118 edges, 66,914 joins and 16 raw successes, all contained in the earlier primitive 55; no four.

For a second inverse route normalize S=Σk_i>0, q_i=k_i/S and T=D/S. All three singleton requirements are points on the same conic y²=2q²−(1+T)q+T. A line through (1,1) of rational slope v gives q=((v−1)²−T)/(v²−2); q<1 for positive complementary pair sums. For three chosen slopes solve Σq_i=1 to determine T. The rational function is T=[Σ(v_i−1)²/(v_i²−2)−1]/[Σ1/(v_i²−2)] when the denominator is nonzero. If some |v_i|<√2, then q_i<1 implies T<3−2v_i<3+2√2. Since some q_i≥1/3 and a_i≥1, S≤(T−q_i)/q_i²<9T and X=4ST<36T²<1224. This range is included in the preceding all-X test. For larger anchors it suffices to test |v_i|>√2, where the denominator is positive. An integral anchor requires 2T/q_i an integer for every i. The finite rational-slope pilot covers 23,031,316 distinct triples of reduced slopes with nonzero numerator of absolute value ≤100 and denominator ≤4. It gave two distinct nondegenerate primitive models with all four candidate marks rational and the anchor integral. In both cases the three pair marks were fractional; the explicit data are in conic-models.json.

## Reproduction

Compile the three C++17 programs. Run pair_anchor for M=1,2 over [1,5000000] to produce integer-5m.tsv and half-5m.tsv, then run calibration.py to recreate seed-models.json and verify the first three positive Pell iterations. With the sibling mixed-pell-quartic/pell_fibers.py available, run follow.py 100 45000 for the 47 new complete searches and dense_specializations.py 28 1200 100 for the denser-pair test. For rational labels use rational_anchor 1 50000. For conic slopes run conic_inverse 100 4 and pass its text output to analyze_conics.py. Raw intermediate files for the 58,534-model single-pair join are reproducible with the optional singleton threshold 1 in pair_anchor; the second scan using the normalized watch list recovered zero distinct additional anchors. The inverse_equal.py subsidiary enumerates fixed signed integer shapes with two pair sums in the same square class and arbitrary D via a factored difference of squares; |k_i|≤140 gave no solution of both singleton equations. These finite results do not bound inputs on other models.
