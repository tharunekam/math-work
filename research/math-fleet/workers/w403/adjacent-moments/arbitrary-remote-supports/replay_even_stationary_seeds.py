"""Independent all-height replay with elementary symmetric coefficients."""
import hashlib,json,math,sys
P=320;Q=1<<P;DEPTH=320;NORM=48;RAW=25;MOD=(1<<DEPTH)-1
assert math.factorial(NORM+1)**2>4*Q
assert (RAW+1)*(RAW+2)//2>DEPTH

def cases(cap):
    out=[];stats=[0,0,0]
    fac=[1]
    for i in range(1,4*cap+8):fac.append(fac[-1]*i)
    for c in range(2,2*cap+5,2):
        for b in range(2,2*cap,2):
            if min(c,b)>cap or c>2*b+4 or b>2*c-2:continue
            stats[0]+=1
            if c==b+2:stats[1]+=1;continue
            if c%3==1:stats[2]+=1;continue
            p,q=sorted((c,b+2))
            F=fac[q]//fac[p]
            h=F.bit_length()-1
            for H in (h,h+1):
                K=1<<H
                M=2;R=1
                while p*M*abs(K-F)<2*max(K,F):
                    if (K*(p*M+1)*(q*M-2)<F*p*q*M*M and
                        F*(q*M+1)*(p*M-2)<K*p*q*M*M):
                        out.append((c,b,R,H))
                    M*=2;R+=1
    return sorted(out,key=lambda z:(z[1],z[0],z[3],z[2])),stats

class Replay:
    def __init__(self,c,b,R,H,budget=3000000):
        self.c,self.b,self.R,self.H=c,b,R,H
        self.factor=math.factorial(max(c,b+2))//math.factorial(min(c,b+2))
        self.small=c<b+2
        self.delta=H-1 if self.small else -H-1
        self.nodes=0;self.open=[];self.last=0;self.full=0
        self.budget=budget
        self.falls=[]
        for q,r in ((c,c),(b+2,b)):
            z=[1]
            for j in range(1,min(NORM,r)+1):z.append(z[-1]*(q-j+1))
            self.falls.append(z)
        self.coeff=[]
        for d in (1,3):
            z=[1]
            for j in range(RAW):z.append(z[-1]*(d+j))
            self.coeff.append(z)
        self.base=[Q,Q]
        self.base[1 if self.small else 0]=(self.factor*Q+(1<<H)-1)>>H
        self.hash=hashlib.sha256()
    def make(self,mask):
        nr=[Q]+[0]*NORM;raw=[1]+[0]*RAW
        count=0;total=0
        for e in range(1,mask.bit_length()):
            if not(mask>>e&1):continue
            count+=1;total+=e
            for j in range(NORM,0,-1):nr[j]+=nr[j-1]>>e
            for j in range(RAW,0,-1):raw[j]=(raw[j]+(raw[j-1]<<e))&MOD
        return nr,raw,count,total,mask
    def add(self,v,e):
        nr,raw,count,total,mask=v
        nr=nr.copy();raw=raw.copy()
        for j in range(NORM,0,-1):nr[j]+=nr[j-1]>>e
        for j in range(RAW,0,-1):raw[j]=(raw[j]+(raw[j-1]<<e))&MOD
        return nr,raw,count+1,total+e,mask|(1<<e)
    def norm(self,v,side):
        nr,raw,count,total,mask=v
        val=sum(nr[j]//fall for j,fall in enumerate(self.falls[side]))
        if side!=(0 if self.small else 1):val=(val*self.factor)>>self.H
        err=8*(count+1)+2*len(self.falls[side])+4
        return val,val+err
    def future(self,side,left,e):
        if not left:return 0
        q=self.c if side==0 else self.b+2
        if left<=64:
            num=2*self.base[side]*((1<<left)-1)
            den=q<<(e-1+left)
        else:num=2*self.base[side];den=q<<(e-1)
        return (num+den-1)//den
    def walk(self,a,b,e):
        self.nodes+=1;self.last=max(self.last,e)
        sc,ss=a[2],a[3];tc,ts=b[2],b[3]
        self.hash.update(f"{e},{sc},{tc};".encode())
        ls=self.c-sc;lt=self.b-tc
        if ls<0 or lt<0:return
        if ls==0 and ss-self.delta<ts+lt*e+lt*(lt-1)//2:return
        if lt==0 and ts+self.delta<ss+ls*e+ls*(ls-1)//2:return
        al,au=self.norm(a,0);bl,bu=self.norm(b,1)
        au+=self.future(0,ls,e);bu+=self.future(1,lt,e)
        if al>bu or bl>au:return
        if ls==lt==0:
            self.full+=1
            self.open.append([self.c,self.b,self.R,self.H,e,str(a[4]),str(b[4]),"full"])
            return
        if e>=DEPTH or self.nodes>=self.budget:
            self.open.append([self.c,self.b,self.R,self.H,e,str(a[4]),str(b[4]),"limit"])
            return
        raw=sum(x*y for x,y in zip(self.coeff[0],a[1]))-sum(x*y for x,y in zip(self.coeff[1],b[1]))
        parity=raw>>e&1
        for x in (0,1):
            y=x^parity
            if x and not ls or y and not lt:continue
            self.walk(self.add(a,e) if x else a,self.add(b,e) if y else b,e+1)
    def run(self,start=None):
        if start is None:
            a=b=self.make(1<<self.R);e=self.R+1
        else:
            e,sm,tm=start
            a=self.make(sm);b=self.make(tm)
            raw=sum(x*y for x,y in zip(self.coeff[0],a[1]))-sum(x*y for x,y in zip(self.coeff[1],b[1]))
            assert raw% (1<<e)==0
        self.walk(a,b,e)
        return {"c":self.c,"b":self.b,"R":self.R,"H":self.H,"nodes":self.nodes,
                "last":self.last,"open":self.open,"full":self.full,"digest":self.hash.hexdigest()}

def run(cap):
    todo,stats=cases(cap)
    rows=[];opens=[];nodes=0;last=0
    for args in todo:
        r=Replay(*args).run()
        rows.append(r);opens+=r["open"];nodes+=r["nodes"];last=max(last,r["last"])
    return {"cap":cap,"pairs":stats[0],"canonical_difference_two":stats[1],"mod_three":stats[2],
       "leading_cases":len(todo),"nodes":nodes,"max_next_exponent":last,
       "open_count":len(opens),"open":opens,"rows":rows,
       "case_sha256":hashlib.sha256(json.dumps(todo,separators=(",",":")).encode()).hexdigest()}
if __name__=="__main__":
    print(json.dumps(run(int(sys.argv[1])),sort_keys=True))
