"""Compile the exact rank verifier, check it against the literal recurrence,
and replay the rank-six remainder of the dimension-threshold theorem."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json

HERE = Path(__file__).resolve().parent
src=HERE/"finite_rank.cpp"
def literal(k,m,n,u):
    z=F(m*n,k)*u
    a={(0,0):F(1)}; den=F(1)
    for i in range(1,k+1):
        h=n-k+i
        for j in range(i):
            d=(m-j)*h-(i-j)*z
            b=h*a[i-1,j]
            if j: b+=(i-j+1)*(m-j)*z*a[i,j-1]+(m-j)*h*a[i-1,j-1]
            a[i,j]=b/d
            den*=d/((m-j)*h)
        a[i,i]=a[i-1,i-1]+z*a[i,i-1]/h
    return a[k,k]*den

def main():
    boards=[(2,2,2),(4,5,8),(5,17,19),(6,6,6),(6,6,359),
            (6,7,8),(6,13,129),(6,358,359),(6,359,359)]
    with TemporaryDirectory(dir=HERE) as tmp:
        exe=Path(tmp)/"finite_rank"
        run(["g++","-O3","-std=c++17",str(src),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        checks=0
        for k,m,n in boards:
            coeff=list(map(int,run([exe,"--poly",str(k),str(m),str(n)],check=True,text=True,capture_output=True).stdout.split()))
            for j in range(k*(k-1)//2+1):
                u=-F(j,3)
                assert sum(c*u**i for i,c in enumerate(coeff))/coeff[0]==literal(k,m,n,u)
                checks+=1
        cmd=[exe,"6","6","359","359"]
        out=run(cmd,check=True,text=True,capture_output=True).stdout
        wanted=354*355//2
        assert out==f"rank 6 m 6..359 max_n 359 strict_disk_cases {wanted}\n"
        print(json.dumps({"method":"GMP integer numerator and strict Schur descent",
             "source_sha256":sha256(src.read_bytes()).hexdigest(),"rank":6,
             "threshold":360,"integer_pairs":wanted,"independent_rational_comparisons":checks,
             "checker_stdout":out.strip(),"scope":"replayable exact arithmetic, not a Lean verdict"},indent=2))
if __name__=="__main__":main()
