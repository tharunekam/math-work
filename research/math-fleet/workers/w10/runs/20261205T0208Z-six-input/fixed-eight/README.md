# Two Pell branches with first slopes 1 and 8

The original MathOverflow question already records an infinite four-input family with these fixed slopes. This calculation gives direct equations for the branch recovered from the census and identifies the published five-input control. No priority claim attaches to the family.

Take positive h,t with h²−2t²=7 and t≥9. Write c=2t²−1, z=(t²−5)/4, r=(h−t)²/4−1 and s=(h+t)²/4−1. Both h and t are odd, and 1<r<z<s. Indeed h≥t+4 and 2(z−r)=t(h−t)−4. One has r+s+2z=c=8z+9 and rs+1=z². At r and s the first factor is visibly square, the second is (2t∓h)², and the third equals (r+z)² or (s+z)². At z the third factor is the product of the first two. The input 1 has product 36t². All four marks are therefore distinct and positive.

Multiplication by 3+2√2 sends (h,t) to (3h+4t,2h+3t). For t≥6 the inverse (3h−4t,3t−2h) stays positive and strictly reduces t; the inequality 3t>2h follows from t²>28. The only seeds with 0<t≤5 are (3,1) and (5,3). This accounts for all positive solutions, although the computation samples only the stated number of steps. In each branch indices 1 through 64 are checked for additional inputs up to ten million by the sibling high-unit squarefree-support sieve. Every reported extra ordinate is squared independently. Small enough coefficient triples also receive a complete continued-fraction projection. For t=3771 the published fifth mark is 666.

Primary source: https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square

```sh
python3 family.py 65 small.jsonl
python3 audit.py > summary.json
```
