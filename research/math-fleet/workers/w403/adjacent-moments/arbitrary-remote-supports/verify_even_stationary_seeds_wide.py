"""Exact leading census plus independent direct reconstruction of emitted prefixes."""
import hashlib,json,math,os,subprocess,sys
from pathlib import Path
P=768
Q=1<<P
MASK=(1<<640)-1

def direct(d,mask):
    e=[1]
    for i in range(1,640):
        if mask>>i&1:
            w=1<<i
            e.append(0)
            for j in range(len(e)-1,0,-1):e[j]+=w*e[j-1]
    ans=0;coef=1
    for j,x in enumerate(e):
        ans+=coef*x
        coef*=d+j
    return ans

def leading(cap):
    cases=[];stats={"pairs":0,"canonical_difference_two":0,"mod_three":0}
    facts=[1]
    for j in range(1,4*cap+8):facts.append(facts[-1]*j)
    assert math.factorial(97)**2>4*Q
    for b in range(2,2*cap,2):
        cmin=max(2,(b+3)//2)
        cmin+=cmin%2
        cmax=2*b+4
        if b>cap:cmax=min(cmax,cap)
        N=b+2
        f=facts[N]//facts[cmin]
        for c in range(cmin,cmax+1,2):
            if c>cmin:
                if c<=N:f//=c*(c-1)
                else:f*=c*(c-1)
            stats["pairs"]+=1
            if c==N:
                assert f==1
                stats["canonical_difference_two"]+=1
                continue
            if c%3==1:
                stats["mod_three"]+=1
                continue
            p,q=min(c,N),max(c,N)
            assert f==facts[q]//facts[p]
            for H in (f.bit_length()-1,f.bit_length()):
                k=1<<H
                assert f!=k
                R=1
                while p*(1<<R)*abs(f-k)<2*max(f,k):
                    M=1<<R
                    if (k*(p*M+1)*(q*M-2)<f*p*q*M*M and
                        f*(q*M+1)*(p*M-2)<k*p*q*M*M):
                        assert R<640
                        fl=(f*Q)//k
                        fu=(f*Q+k-1)//k
                        cases.append((c,b,R,H,fl,fu))
                    R+=1
    return cases,stats

def verify_samples(output):
    count=0;full=0;seen=set();factor_cache={}
    for line in output.splitlines():
        z=line.split()
        if z[0]=="sample":
            c,b,H,sc,tc,sm,tm,mo,mt,sn,tn=map(int,z[1:])
            assert sm.bit_count()==sc and tm.bit_count()==tc
            assert direct(1,sm)&MASK==mo
            assert direct(3,tm)&MASK==mt
            key=c,b
            if key not in factor_cache:
                factor_cache[key]=math.factorial(max(c,b+2))//math.factorial(min(c,b+2))
            factor=factor_cache[key]
            for ordinary,cnt,mask,value in ((True,sc,sm,sn),(False,tc,tm,tn)):
                terminal=c if ordinary else b+2
                num=Q*direct(terminal-cnt+1,mask)
                den=1<<sum(e for e in range(1,640) if mask>>e&1)
                for j in range(cnt):den*=terminal-j
                if ordinary!=(c<b+2):
                    num*=factor
                    den*=1<<H
                assert value*den<=num
                assert num<=(value+4*(cnt+1)+(cnt>96))*den
            count+=1;seen.add((c,b,H,sm,tm))
        elif z[0]=="full":
            c,b,R,H,sm,tm=map(int,z[1:])
            assert direct(1,sm)!=direct(3,tm),"actual equality"
            full+=1
    return {"samples_checked":count,"distinct_samples":len(seen),"complete_prefixes_checked":full}

def run(cap,root):
    # Recursive fixed-width states require a larger POSIX stack at this working precision.
    import resource
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    needed=256*1024*1024
    if soft!=resource.RLIM_INFINITY and soft<needed:
        assert hard==resource.RLIM_INFINITY or hard>=needed
        resource.setrlimit(resource.RLIMIT_STACK,(needed,hard))
    cases,stats=leading(cap)
    inp="".join(" ".join(map(str,row))+"\n" for row in cases)
    exe=str(Path(root)/"even_seed_wide")
    subprocess.run(["g++","-O3","-std=c++17",str(Path(root)/"even_seed_wide.cpp"),"-o",exe],check=True)
    result=subprocess.run([exe],input=inp,text=True,capture_output=True,check=True)
    audit=verify_samples(result.stdout)
    rows=[z for z in result.stdout.splitlines() if z.startswith("row ")]
    parsed_rows=[list(map(int,z.split()[1:])) for z in rows]
    opens=[z for z in parsed_rows if z[6]]
    summary=result.stdout.splitlines()[-1].split()
    assert summary[0]=="summary" and int(summary[1])==len(cases)==len(rows)
    assert int(summary[4])==sum(z[6] for z in opens)
    assert int(summary[5])==audit["samples_checked"]
    assert int(summary[6])==audit["complete_prefixes_checked"]
    return {"cap":cap,"domain":"c,b positive even; min(c,b)<=cap; c<=2b+4; b<=2c-2",
       "leading_precision":P,"binary_depth":640,**stats,
       "leading_cases":len(cases),"nodes":int(summary[2]),"max_next_exponent":int(summary[3]),
       "open_count":int(summary[4]),"open_rows":opens,"rows":parsed_rows,**audit,"tree_digest":summary[7],
       "case_sha256":hashlib.sha256(inp.encode()).hexdigest(),
       "row_sha256":hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest(),
       "sample_log_sha256":hashlib.sha256(result.stdout.encode()).hexdigest()}
if __name__=="__main__":
    print(json.dumps(run(int(sys.argv[1]),Path(__file__).parent),sort_keys=True))
