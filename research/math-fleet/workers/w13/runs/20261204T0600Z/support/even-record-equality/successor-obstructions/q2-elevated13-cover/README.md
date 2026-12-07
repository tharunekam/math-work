# Recover the four-prime parameter-class extension

This ordinary mathematical result was first computed after 56f232bc549dc0487db9f841ba67b76f33d7bdd1 but was not pushed because of HTTP 403. On December 7 2026, all 11 SHA-256 hashes in the original local packet were checked and both exact replay programs were rerun under Python 3.13.5 and Node v22.16.0. The outputs agreed byte for byte with each other and with the archive. This recovery copies the three principal source files and the two outputs; the original local archive also has exploratory scripts. No Lean kernel verification is asserted.

Let ell>13 be prime, r=2(5460*13^ell)^(ell-1), n=r+2ell^6-2, and W=360360 divide n. Prior exact classification in q2-elevated13 gives ell=9 mod10, ell=2 or 9 mod11, ell^6=1 mod13. Put M0=3603600, M=M0*17*19*31=36082846800. Good implies n mod19 in {7,11,14,15}, with respectively j=7,30,14,15, and 19j divides n-j. The previous result gives 5,603,904 surviving parameter classes mod M, in 139 endpoint cells.

For each extra prime p in {41,53,131,1301}, p-1 divides M0, p does not divide M, and 5460*13 is coprime to p. For e=ell mod(p-1) and a=ell mod p, n equals 2(5460*13^e)^(e-1)+2a^6-2 modulo p by Fermat. The accompanying witness table covers every permissible t=ell mod2600 and each of the four shifts. For j=7 use (p,a)=(41,14), for j=14 use (41,11). The other rows are:

| ell mod130 | j=15 (p,a) | j=30 (p,a) |
|---|---|---|
| 9 | (1301,60) | (53,1) |
| 29 | (131,26) | (131,17) |
| 49 | (131,62) | (1301,491) |
| 69 | (131,62) | (1301,360) |
| 79 | (131,8) | (53,4) |
| 129 | (1301,610) | (131,18) |

Exactly 120 permissible units mod2600 and 480 table entries are verified. As 2600 divides M0, the table covers all 17280 base unit classes and their 69120 class/shift pairs. Fix ANY locally surviving parameter class A mod M. Its endpoint residues and paired test are constant on A. Select (p,a) for its modulo-19 shift. CRT gives a unit class A' mod Mp with A'=A mod M, A'=a mod p, since 0<a<p. Dirichlet supplies infinitely many prime ell in that class. By the displayed formula p divides n-j. Thus 19jp divides n-j. The number n-j exceeds (19jp)^2 by the size bound checked in the replay. Divisors of 19jp and their complementary divisors give at least twice tau(19jp)=4tau(19j) divisors of n-j, since p is coprime to 19j. These lower bounds are 16,32,32,64 at shifts 7,14,15,30, strictly exceeding j+2. All occur after r, because j<2ell^6-2. If r is an actual strict record, the next strict record occurs no later than n-j.

Therefore EVERY surviving parameter class modulo M has infinitely many prime parameters with actual endpoint failure, not merely every endpoint cell. This is a limitation theorem for the specified fixed local sieve; it does not exclude every member of a surviving parameter class, establish Good, or solve the root. Formalize the Fermat and CRT/Dirichlet argument and compile the exact finite draft under refreshed pins. Local lake is absent, exit 127. No root submission.
