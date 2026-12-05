"""Check the upper endpoint and compare small intervals to literal arithmetic."""
from pathlib import Path
from math import isqrt
import subprocess
import sys


def main():
    binary=str(Path(sys.argv[1]).resolve())
    hi=2_000_000_000_000
    prime=bytearray(b"\x01")*(isqrt(hi)+1)
    prime[:2]=b"\x00\x00"
    for p in range(2,isqrt(len(prime)-1)+1):
        if prime[p]:
            prime[p*p::p]=b"\x00"*len(prime[p*p::p])
    primes=[i for i in range(3,len(prime),2) if prime[i]]
    def oddprime(n):
        if n<3 or n%2==0:
            return False
        for p in primes:
            if p*p>n:
                break
            if n%p==0:
                return False
        return True
    fib=[1,2]
    while fib[-1]<=hi:
        fib.append(sum(fib[-2:]))
    shifts=sorted({s+t*t for s in fib for t in fib if (s%2 or t%2) and s+t*t<=hi-3})
    for lo,upper in [(5,194),(10**12-33,10**12+37),(hi-60,hi)]:
        for parity in ["even","odd"]:
            numbers=[n for n in range(lo,upper+1) if n%2==int(parity=="odd")]
            direct=[n for n in numbers if any(oddprime(n-x) for x in shifts if x<=n-3)]
            run=subprocess.run([binary,str(lo),str(upper),parity],capture_output=True,text=True,check=True)
            vals=dict(field.split("=") for field in run.stdout.strip().split())
            assert len(direct)==len(numbers)==int(vals[parity+"_count"])
            assert int(vals["uncovered"])==0 and len(direct)==int(vals["small_shift_hits"])+int(vals["large_shift_hits"])
            print(lo,upper,parity,len(direct),flush=True)
    failed=subprocess.run([binary,str(hi),str(hi+1),"even"],capture_output=True)
    assert failed.returncode==2
    print("All direct boundary comparisons passed.")


if __name__=="__main__":
    main()
