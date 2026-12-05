# Three small inputs with a large third coefficient

Fix 10≤a≤35, a<b≤85, 24,001≤c≤10^11 and a prospective input 1≤x≤160. Let k be the squarefree kernel of (ax+1)(bx+1). The product of all three factors is square exactly when cx+1=ku². Since k is coprime to x, take all roots of u²=k⁻¹ modulo x. Each arithmetic progression gives every coefficient in the height interval once. Count all its incidences, including coefficients with just one mark. The small audit independently tested all inputs and coefficients by direct integer square roots.

The 1,625 coefficient pairs produced 633,257,688 incidences. Exactly 24 triples have three or more inputs in this window. Exhaustive Pell projections for those 24 through 10^100 gave two triples with four marks and 22 with three. The four-input triples are (24,25,1092649) at 1,2,70,1821 and (24,46,6539062) at 1,2,126,5923. The exact ordinates and per-triple receipts are in pell.json. Models with fewer than three small marks are outside the Pell follow-up.

```sh
python3 incidence.py 10 11 16 30 1 5000 audit.jsonl --audit
python3 incidence.py 10 35 85 160 24001 100000000000 hits.jsonl
python3 summarize.py
```
