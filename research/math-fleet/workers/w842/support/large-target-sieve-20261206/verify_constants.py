from math import prod,isqrt
P=[1301,1303,1307,1319,1321]
M=17*1321**2*30000
M0=2162148229120
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in P)
assert prod(P)>1300*M0
assert M>1622*1621//2
assert M==889970910000
assert 21**16>2*20**16
assert 27**149*20**20 > (1301*21)**20*10**149
# e > 27/10, by its partial series through 5!
assert 163*10>27*60
# Far-band slack: 1300*(T(k-1)+3)-648*(k+1)^2-2.
def slack(k): return 1300*((k-1)*(k-2)//2+3)-648*(k+1)**2-2
assert slack(1623)==4550 and slack(1624)>slack(1623)
assert slack(1625)-2*slack(1624)+slack(1623)==4
print({'candidate_primes':P,'product':prod(P),'old_g_upper':1300*M0,'new_cutoff':M,'far_k_start':1623,'far_slack':slack(1623),'probability_inequalities':'passed'})
