# MO 511399 regular and four-witness families

The source asks for any three distinct positive integers with six distinct positive integral square-product arguments. All four-witness input formulas are taken from Dujella’s question and its edits. The Sadowski five-witness Pell family is a separate experiment. [Original statement](https://mathoverflow.net/questions/511399)

## Regular family and doubling

Let c=a+b+abd with positive integers a<b and d. Then (ad+1)(bd+1)=cd+1, so d is a witness. On the model Y²=(X+ab)(X+ac)(X+bc), put P=(0,abc) and recover the argument x=X/(abc). The tangent has slope (a+b+c)/2. Its doubled abscissa is p=((a+b+c)²−4(ab+ac+bc))/(4abc)=(abd²−4)/(4c).

If p is a positive integer, put t=d−4p. The identity ab d t=4p(a+b)+4 implies t≥1. For t≥2 the left side is at least ab(8p+4), which is strictly too large since 2ab>a+b and ab>1. Thus t=1 and 4p(ab−a−b)=4−ab. For 2≤a<b, the left side is positive and the right side negative. Therefore a=1, b=4p+4, d=4p+1 and c=(4p+3)². Substitution proves the converse. The known two positive arguments are p and d. This characterizes this restricted construction.

## Finite computations

For triples (1,b,c), write x+1=d u² with d squarefree. Any prime occurring to odd order in x+1 must also divide bx+1 or cx+1, hence divides b−1 or c−1. The sieve enumerates squarefree d dividing the radical of (b−1)(c−1), clips at X+1 and checks every u with d u²≤X+1. Quadratic-residue filters discard necessary failures. GMP checks the full integer product. Native arithmetic for d u² is bounded by X+1≤2⁶³, and modular products are reduced at intermediate steps. Every recorded witness is independently rechecked with Python integer square root by summarize.py.

Elliptic searches use the exact rational group law and all four rational 2-torsion translates. They evaluate coefficient vectors of bounded L1 norm, identifying opposite vectors since x(P)=x(−P). Generator abscissas are explicit in elliptic_input.py and dujella_pell.py. The search makes no Mordell–Weil generation or saturation claim. All assertions and recorded counts refer to the ranges in completed-ranges.json.

The Andrašek family at k=3 recovers (1,55,276) and all five previously known arguments, including 4870844. Regular-doubling parameters p=8 and p=36 gave a third argument (4 and 13 respectively). No six-witness triple was found in the enumerated ranges. For the additional Dujella family on 6a+1=p² and 3p²+5=2q², the small arguments 2,3,8 generate a fourth through exact elliptic addition in each sampled case.

To reproduce, build sieve.cpp and elliptic.cpp using g++ -O3 -std=c++20 and -lgmpxx -lgmp. Pipe generate.py FAMILY FIRST LAST X into sieve. Pipe elliptic_input.py SIEVE_TSV RADIUS into elliptic; dujella_pell.py RADIUS STEPS directly supplies the Pell group inputs. Prefixing PYTHONDONTWRITEBYTECODE=1 keeps the work directory clean.
