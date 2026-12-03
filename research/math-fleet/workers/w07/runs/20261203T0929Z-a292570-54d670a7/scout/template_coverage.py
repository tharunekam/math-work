"""Count the permutations proved by a given pair using its ten digit transitions."""
from functools import cache

def covered(n,m):
    aa = list(map(int,str(n)[::-1]))
    bb = list(map(int,str(m)[::-1]))
    c=0
    specification={}
    for a,b in zip(aa,bb):
        co,z = divmod(a+b+c,10)
        specification[a]=(b,c,co,z)
        c=co
    final = c
    assert sorted(aa)==sorted(bb)==list(range(10)) and set(str(n+m))>=set('0123456789')

    @cache
    def count(used,c):
        if used==1023:return int(c==final)
        result=0
        for a,(b,ci,co,out) in specification.items():
            if used & (1<<a) or ci!=c:continue
            if used.bit_count()==9 and (a==0 or b==0 or (co==0 and out==0)):continue
            result+=count(used|(1<<a),co)
        return result
    return count(0,0),count.cache_info().currsize,specification
for n,m in [(1023456789,1023456789),(9876543210,9743502168),(9012345678,3986410752)]:
    ncovered,nstates,_=covered(n,m)
    print(n,m,n+m,ncovered,nstates)
