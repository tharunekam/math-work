"""Exact closure of two finite Pascal arrays under joins and lexicographic products."""
from math import comb
import json

def run(B=96,M=3):
    choose=[[comb(n,i) for i in range(n+1)] for n in range(2*B+1)]
    base=lambda a,b:1+a*b
    excess=lambda a,b:choose[a+b][a]-base(a,b)
    seed=[[1,1,1,1],[1,2,3,4],[1,3,6,9],[1,4,9,18]]
    den=64*16**(B-2)
    weights=[den,den,den//64]
    stop,high=4,True
    for i in range(3,B+1):
        if i>stop:
            stop,high=stop*stop,not high
        weights.append(weights[-1]*(9 if high else 1)//16)
    T=lambda j: [1,4,16,256][j] if j<4 else B+1
    initial=[[[0]*(B+1) for _ in range(B+1)] for _ in range(2)]
    for b in range(B+1):
        for a in range(b+1):
            D=b if b>16 else 1
            raw=sum(weights[i]*choose[a][i]*choose[b][i]*(16 if b>16 and i>=2 else D)
                    for i in range(a+1))
            floor=raw//(D*den)
            x,y=min(a,3),min(b,3)
            seeded=max(floor,base(a,b)+seed[x][y]-base(x,y))
            extended=floor
            for x,y in ((a,b),(b,a)):
                for s in range(1,max(x,y,M)+1):
                    weight=1 if s<=M else 1<<(s*s)
                    extended=max(extended,base(a,b)+(excess(min(x,s),y)+weight-1)//weight,
                        base(a,b)+excess(min(x,s),max(0,y-T(s))))
            for H,val in zip(initial,(seeded,extended)):
                H[a][b]=H[b][a]=val-1
    def closure(V,lex):
        H=[[0]*(B+1) for _ in range(B+1)]
        changed=pc=sc=lc=0
        for a in range(B+1):
            for b in range(B+1):
                w=V[a][b]
                if a:w=max(w,H[a-1][b])
                if b:w=max(w,H[a][b-1])
                for i in range(1,a):
                    w=max(w,H[i][b]+H[a-i][b])
                    sc+=1
                for j in range(1,b):
                    w=max(w,H[a][j]+H[a][b-j])
                    sc+=1
                if lex and a and b:
                    for i in range(1,a+1):
                        if a%i:continue
                        for j in range(1,b+1):
                            if b%j or (i,j)==(1,1) or (i,j)==(a,b):continue
                            w=max(w,H[i][j]*H[a//i][b//j])
                            lc+=1
                H[a][b]=w
                changed+=int(w>V[a][b])
                if a and b:
                    assert w<=H[a-1][b]+H[a][b-1]+1
                    pc+=1
        failures=[]
        total=strict=0
        for a in range(1,B+1):
            for b in range(1,B+1):
                for c in range(1,B//a+1):
                    for d in range(1,B//b+1):
                        left,right=H[a][b]*H[c][d],H[a*c][b*d]
                        total+=1
                        strict+=int(left<right)
                        if right<left:failures.append([a,b,c,d,str(left),str(right)])
        if lex:assert not failures
        return dict(changed_cells=changed,additive_splits=sc,proper_product_splits=lc,
            pascal_checks=pc,all_product_checks=total,strict_product_checks=strict,
            failed_product_checks=len(failures),first_product_failures=sorted(failures)[:4],
            last_diagonal_mass=str(H[-1][-1]))
    return dict(degree=B,models={name:{"joins":closure(V,False),"joins_and_products":closure(V,True)}
        for name,V in zip(("true_four_by_four_seed","whole_binomial_test_rows"),initial)})

if __name__=="__main__":
    print(json.dumps(run(),indent=2))
