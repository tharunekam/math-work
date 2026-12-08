from math import isqrt
LIMIT = 12000
MAX_R = 16
k = 2**18
# Uniform cap = (65/64)(1+53^-10); exact strict integer cutoff.
num, den = 65*(53**10+1), 64*53**10
powers = [1]
for x in range(LIMIT):
    powers.append(53*powers[-1])
lo = [p.bit_length() for p in powers]
hi = [((num*p-1)//den).bit_length()-1 for p in powers]
valid = [x for x in range(1,LIMIT+1) if lo[x]<=hi[x]]
assert num < 2*den
assert 1000 < 53**3
# Every odd d <= 1000 has at most sixteen sectors.
counts = {d:sum(d%i==0 for i in range(1,d+1)) for d in range(1,1001,2)}
assert max(counts.values()) == MAX_R
# DP A: minimize sum of binary exponents. A state exceeding the joint
# cap can be discarded, since each additional normalized ratio is >1.
state = {0: (0, ())}
answers = {}
for r in range(1, MAX_R+1):
    nxt = {}
    for s,(b,word) in state.items():
        for x in valid:
            t=s+x
            if t>LIMIT: break
            y=b+lo[x]
            if y<=hi[t] and (t not in nxt or y<nxt[t][0]):
                nxt[t]=(y,word+(x,))
    state=nxt
    if state:
        m=min(state)
        b,w=state[m]
        assert sum(w)==m and len(w)==r
        assert den*(1<<b)<num*powers[m]
        answers[r]=m
        print(f'r={r:2d} minimum={m:5d} witness={w} binary_width_sum={b-1} states={len(state)}')
    else:
        answers[r]=LIMIT+1
        print(f'r={r:2d} no relaxed survivor <= {LIMIT}')
# DP B: a ratio in (1,cap) has a UNIQUE possible exponent. Reconstruct
# reachability from totals alone, using ceil-log addition without min-plus.
# For each reachable total t at level r, there must be a last term x
# and a predecessor t-x whose unique powers multiply to the unique power.
reachable={0}
for r in range(1,MAX_R+1):
    next_reach=set()
    for t in valid:
        for x in valid:
            if x>t: break
            s=t-x
            if s in reachable and (0 if s==0 else lo[s])+lo[x]==lo[t]:
                next_reach.add(t)
                break
    reachable=next_reach
    assert min(reachable,default=LIMIT+1)==answers[r]
print('independent reverse reachability agrees for all 16 sector counts')
print('realized sector counts for odd d <=1000:', sorted(set(counts.values())))
assert answers[1]==114 and answers[2]==250
assert max(answers.values())<k-3
