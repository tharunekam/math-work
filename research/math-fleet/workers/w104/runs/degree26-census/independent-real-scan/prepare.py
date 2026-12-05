M=2**26-1
can=lambda d:min((d<<i)%M for i in range(26))
a={int(s) for s in open('real_survivors.tsv') if not s.startswith('#')}
b={d for d in a if can(pow(d,-1,M)) in a}
assert a==b
c={can(M-1)}
for k in range(2,13,2):
 for d in [2**k+1,2**(2*k)-2**k+1]:
  c.update([can(d),can(pow(d,-1,M))])
assert len(c)==25 and c<=b
open('two_sided_survivors.tsv','w').write('\n'.join(map(str,sorted(b)))+'\n')
open('classical.tsv','w').write('\n'.join(map(str,sorted(c)))+'\n')
