"""Exact finite checks of majority pairing, soundness and the density constant."""
from itertools import product
from math import comb
from hashlib import sha256
import json

def verify():
    totals={'majority_cases':0,'enumerated_words':0,'paired_words':0,'cost_cases':0,'density_cases':0}
    h=sha256()
    for card in range(9):
        for good in range((card+1)//2,card+1):
            for B in range(8):
                count=sum(comb(B,j)*good**j*(card-good)**(B-j) for j in range((B+1)//2,B+1))
                assert 2*count>=card**B
                totals['majority_cases']+=1
                if card**B<=50000:
                    swap=lambda v: v+good if v<card-good else v-good if v>=good else v
                    winners=lambda w: 2*sum(x<good for x in w)>=B
                    brute=0
                    for w in product(range(card),repeat=B):
                        brute+=winners(w)
                        if not winners(w):
                            mate=tuple(swap(x) for x in w)
                            assert winners(mate) and tuple(swap(x) for x in mate)==w
                            totals['paired_words']+=1
                    assert brute==count
                    totals['enumerated_words']+=card**B
                h.update(f'M {card} {good} {B} {count}\n'.encode())
    for B in range(1,8):
        for d in range(1,13):
            for n in range(19):
                # Every positive block costs at least floor(n/d)+1 violations.
                cost=n//d+1
                for s in range(B+1):
                    min_u=s*cost
                    if 2*d*min_u<=B*n:assert 2*s<B
                    if 2*s>=B:assert 2*d*min_u>B*n
                    totals['cost_cases']+=1
                    h.update(f'C {B} {d} {n} {s} {min_u}\n'.encode())
    for d in range(1,257):
        for D in range(d,2*d+201):
            blocks=D//d
            assert D<=2*d*blocks and 0<blocks
            totals['density_cases']+=1
            h.update(f'D {d} {D} {blocks}\n'.encode())
    return {**totals,'sha256_of_exact_case_rows':h.hexdigest()}
if __name__=='__main__':print(json.dumps(verify(),indent=2))
