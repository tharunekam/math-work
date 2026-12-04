from complete import *
from functools import lru_cache
def oracle(shared,first,second):
    r,s=shared;t,u=first;m,n=second
    def evalu(x):
        G=(x-r)*(x-s);G1=(x-t)*(x-u);G2=(x-m)*(x-n)
        # 4Q/v consists of 4G and the signed difference between the two
        # auxiliary monic quadratics; their quartic remainders agree.
        z=(4*G+G1-G2)**2-16*G*G1
        assert z==(4*G-G1+G2)**2-16*G*G2
        return z
    D=evalu(0);B=(evalu(1)+evalu(-1))//2-D;AC=(evalu(1)-evalu(-1))//2
    C=(evalu(2)-D-4*B-2*AC)//6;A=AC-C
    for x in [-3,3,r,s,t,u,m,n]:
        assert evalu(x)==D+A*x+B*x*x+C*x**3
    return A,B,C,D
@lru_cache(maxsize=None)
def products(R,P):
    return {P+4*R+sgn*(a+b) for a,b in factors(4*R*P)for sgn in [-1,1]}-{0}
def main():
    N=12;stats=Counter()
    for six in combinations(range(1,N+1),6):
        for shared in combinations(six,2):
            rem=tuple(i for i in six if i not in shared)
            for i in range(1,4):
                first=rem[0],rem[i];second=tuple(j for j in rem if j not in first)
                A,B,C,D=oracle(shared,first,second)
                assert (A,B,C,D)==coefficients(shared,first,second)
                stats['unrestricted_six_mark_assignments']+=1
                square=D>0 and isqrt(D)**2==D
                assert (prod(second) in products(prod(shared),prod(first)))==square
                if square:
                    stats['positive_square_D']+=1
                    assert reconstruction(shared,first,second)
    examples=[]
    for sh,first,second,wantv,abc in [
        ((7,11),(14,9),(5,8),F(2),None),
        ((48,15),(24,99),(8,3),F(1,12),(F(1,6),F(1,6),F(1)))]:
        v,co=reconstruction(sh,first,second)
        expected=[F(2),F(1),F(0)] if abc is None else [sum(abc),sum(a*b for a,b in combinations(abc,2)),prod(abc)]
        assert v==wantv and co==expected
        examples.append(dict(shared=sh,first=first,second=second,v=str(v),ABC=list(map(str,co))))
    nz=json.loads((D0/'nine-seeds.json').read_text());assert not any(
        j['rational_square_discriminant'] for row in nz['cases']for j in row['same_model_joins'])
    counts=[(row['abc'],len(row['same_model_joins']))for row in nz['cases']]
    summary=dict(small_oracle=dict(stats),positive_marks_controls=examples,known_quartet_shared_pairs=counts,known_models_with_rational_second_factorization=0)
    (D0/'oracle.json').write_text(json.dumps(summary,indent=2)+'\n');print(summary)
if __name__=='__main__':main()
