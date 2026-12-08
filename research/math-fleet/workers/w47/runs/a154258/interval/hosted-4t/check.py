"""Independent literal Fibonacci shifts and a trial-division audit of extremal witnesses."""
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys

TOP=4_000_000_000_000
CAP=1<<21

class Oracle:
    def __init__(self, bound):
        flags=bytearray([1])*(isqrt(bound)+1)
        flags[:2]=b"\0\0"
        for p in range(2,isqrt(len(flags)-1)+1):
            if flags[p]:
                flags[p*p::p]=bytes(len(flags[p*p::p]))
        self.primes=[p for p in range(3,len(flags),2) if flags[p]]
        fib=[1,2]
        while fib[-1]<=bound: fib.append(fib[-2]+fib[-1])
        self.pairs=[{},{}]
        for s,fs in enumerate(fib,2):
            for t,ft in enumerate(fib,2):
                shift=fs+ft*ft
                if shift>bound-3: break
                if fs%2 or ft%2:
                    self.pairs[(shift+1)%2].setdefault(shift,(s,t))
        self.shifts=[sorted(d) for d in self.pairs]

    def divisor(self,n):
        assert n>=3 and n%2==1
        for p in self.primes:
            if p*p>n: break
            if n%p==0: return p
        return None

    def first(self,n):
        factors=[]
        for d in self.shifts[n%2]:
            if d>n-3: break
            p=self.divisor(n-d)
            if p is None:
                s,t=self.pairs[n%2][d]
                return dict(n=n,shift=d,prime=n-d,s=s,t=t,lower_shift_factors=factors)
            factors.append([d,p])
        return None

def parse(text):
    rows=[]
    for line in text.splitlines():
        if not line.startswith("low="): raise AssertionError(line)
        row=dict(x.split("=",1) for x in line.split())
        rows.append({k:v if k=="parity" else int(v) for k,v in row.items()})
    return rows

def boundary(binary,legacy):
    oracle=Oracle(TOP)
    for lo,hi in [(5,5),(6,6),(5,194),(2**20-1,2**20+3),
                  (10**12-34,10**12+37),(2*10**12-63,2*10**12+5),(3*10**12-4,3*10**12+70),(TOP-64,TOP)]:
        truth=[oracle.first(n) for n in range(lo,hi+1)]
        assert all(truth)
        for cap in [0,5,63,1<<18,CAP]:
            rows=parse(subprocess.run([binary,str(lo),str(hi),str(cap)],capture_output=True,text=True,check=True).stdout)
            assert [r["parity"] for r in rows]==["even","odd"]
            for parity,row in enumerate(rows):
                data=[r for r in truth if r["n"]%2==parity]
                large=[r for r in data if (r["shift"]+(parity==0))//2>cap]
                peak=max((r["shift"] for r in large),default=0)
                arg=next((r["n"] for r in large if r["shift"]==peak),0)
                assert (row["low"],row["high"],row["count"],row["small_hits"],row["large_hits"],row["uncovered"],
                        row["largest_large_minimum_shift"],row["first_maximizer"])==(
                            lo,hi,len(data),len(data)-len(large),len(large),0,peak,arg)
                if cap==(1<<18) and hi<=2*10**12:
                    previous=subprocess.run([legacy,str(lo),str(hi),row["parity"]],capture_output=True,text=True,check=True)
                    old=parse(previous.stdout)[0]
                    assert (old[row["parity"]+"_count"],old["small_shift_hits"],old["large_shift_hits"])==(
                        row["count"],row["small_hits"],row["large_hits"])
        print(json.dumps({"literal_interval":[lo,hi],"inputs":len(truth),"caps":[0,5,63,1<<18,CAP]}),flush=True)
    for lo,hi in [(4,5),(TOP,TOP+1),(100,99)]:
        assert subprocess.run([binary,str(lo),str(hi)],capture_output=True).returncode==2
    print("All joint and independent two-parity checks passed.")

def shard(binary,shard_id,dest):
    assert 1<=shard_id<=10
    low=3_000_000_000_001+(shard_id-1)*100_000_000_000
    high=low+100_000_000_000-1
    oracle=Oracle(TOP)
    records=[]
    for lo in range(low,high+1,5_000_000_000):
        hi=lo+5_000_000_000-1
        output=subprocess.run([binary,str(lo),str(hi)],text=True,capture_output=True)
        print(output.stdout,end="",flush=True)
        if output.stderr: print(output.stderr,file=sys.stderr,flush=True)
        output.check_returncode()
        rows=parse(output.stdout)
        assert [r["parity"] for r in rows]==["even","odd"]
        for parity,row in enumerate(rows):
            assert (row["low"],row["high"],row["count"],row["uncovered"])==(lo,hi,2_500_000_000,0)
            assert row["small_hits"]+row["large_hits"]==row["count"]
            if row["large_hits"]:
                n=row["first_maximizer"]
                assert lo<=n<=hi and n%2==parity
                cert=oracle.first(n)
                assert cert and cert["shift"]==row["largest_large_minimum_shift"]
                assert (cert["shift"]+(parity==0))//2>CAP
                row["independent_extremum"]=cert
            else:
                assert row["first_maximizer"]==row["largest_large_minimum_shift"]==0
            records.append(row)
        Path(dest).write_text(json.dumps({"shard":shard_id,"low":low,"high":high,"rows":records},separators=(",",":"))+"\n")
    assert len(records)==40 and sum(r["count"] for r in records)==100_000_000_000
    print("checked_shard",shard_id,"first",low,"last",high,"covered",sum(r["count"] for r in records),flush=True)

if __name__=="__main__":
    if sys.argv[1]=="boundary": boundary(sys.argv[2],sys.argv[3])
    elif sys.argv[1]=="shard": shard(sys.argv[2],int(sys.argv[3]),sys.argv[4])
    else: raise ValueError("unknown operation")
