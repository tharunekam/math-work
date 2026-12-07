from math import comb
import json

def certify(p,q,targets):
    for m in range(2,1000):
        d=(p-q)*m//p
        rows=[]
        for r,u,v in targets:
            inside=comb(d,r)
            slope=comb(d,r-1)
            whole=comb(m,r)
            factor=inside+(m-d)*slope
            num=p*factor-q*m*slope
            den=q*whole
            loss=q*m*factor
            margin=v*num-u*den
            if margin<=0:
                break
            rows.append(dict(m=m,d=d,r=r,u=u,v=v,den=str(factor),Cm=str(whole),s=str(slope),
                             slope_n=str(num),slope_d=str(den),loss=str(loss),margin=str(margin),
                             minD=str((v*loss+margin-1)//margin)))
        else:
            assert all(int(row["minD"])<=(1<<18) for row in rows)
            return dict(p=p,q=q,m=m,d=d,cutoff=32*(m-1),rows=rows)
    raise AssertionError("no pin count in range")

def run():
    return [certify(2,1,[(2,49,100),(3,6,25)]),certify(3,2,[(2,4,25),(3,1,20)])]

if __name__=="__main__": print(json.dumps(run(),indent=2))
