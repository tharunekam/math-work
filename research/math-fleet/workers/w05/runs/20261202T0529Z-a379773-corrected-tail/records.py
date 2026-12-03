"""Enumerate canonical prime exponents for A379773 up to an integer bound."""
import argparse
import json


def records(limit):
    primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]
    best = {}
    visits = 0
    def walk(i, value, cap, values, A, B, C, D):
        nonlocal visits
        p=primes[i]
        for e in range(1,cap+1):
            value *= p
            if value>limit: return
            if i == 0 and e < 3: continue
            a,b,c,d = A*e,B*(e-1),C*(e//2+1),D*(e//2)
            exps=values+(e,)
            if i:
                score = a-b-c+d
                visits+=1
                if score not in best or value < best[score][0]:
                    best[score]=(value, exps)
            if e>1:
                walk(i+1,value,e,exps,a,b,c,d)
    walk(0,1,limit.bit_length(),(),1,1,1,1)
    ans=[];top=-1
    for value,e,s in sorted((v,e,s) for s,(v,e) in best.items()):
        if s>top: ans.append((value,e,s));top=s
    return visits,ans


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('digits',type=int); args=parser.parse_args()
    count,rows=records(10**args.digits)
    print(json.dumps({'bound_digits':args.digits,'candidates':count,'records':len(rows),
                      'last_singleton':[(i+1,x,list(e),s) for i,(x,e,s) in enumerate(rows) if e[-1]==1][-3:],
                      'last_record':rows[-1]}))
