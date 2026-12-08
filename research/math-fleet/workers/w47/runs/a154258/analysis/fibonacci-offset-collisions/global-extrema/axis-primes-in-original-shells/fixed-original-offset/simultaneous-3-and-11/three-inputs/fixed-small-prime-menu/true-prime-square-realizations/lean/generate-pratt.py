"""Generate a Lean Lucas certificate for every node in the full n−1 factor trees."""
import json, math, pathlib, subprocess, sys

def factors(n):
    script=f'v=factor({n});for(j=1,matsize(v)[1],print(v[j,1]," ",v[j,2]))\n'
    job=subprocess.run(["gp","-q","-f","-s","256M"],input=script,text=True,capture_output=True,check=True)
    if job.stderr.strip(): raise ValueError(job.stderr)
    result=[tuple(map(int,s.split())) for s in job.stdout.splitlines() if s.strip()]
    assert math.prod(p**e for p,e in result)==n
    return result

def make(row):
    ident=row["id"]
    lines=["import KnownOrder","import TrueProfile"+ident,"","set_option maxHeartbeats 0",
           "set_option maxRecDepth 150000","namespace A154258.Positive"+ident,"open KernelPratt Pocklington",""]
    done=set()
    def prove(n):
        if n in done: return
        if n<10000:
            assert n>=2 and all(n%i for i in range(2, math.isqrt(n)+1))
            lines.append(f"private theorem v{n} : Nat.Prime {n} := by norm_num1\n")
        else:
            fs=factors(n-1)
            for q,_ in fs: prove(q)
            base=next(a for a in range(2,100000) if pow(a,n-1,n)==1 and all(pow(a,(n-1)//q,n)!=1 for q,_ in fs))
            qs=[q for q,e in fs for _ in range(e)]
            fmt="["+", ".join(map(str,qs))+"]"
            lines.extend([f"private theorem v{n} : Nat.Prime {n} := by",
                          f"  apply prime_of_checked {n} {base} {fmt} (by decide +kernel)",
                          f"  · exact power_one (lowBits {(n-1).bit_length()} ({n}-1)) (by decide +kernel) (by decide +kernel)",
                          "  ·"])
            for q,_ in fs:
                lines.append(f"    have c{q} : ({base} : ZMod {n})^(({n}-1)/{q}) ≠ 1 :=")
                lines.append(f"      power_ne_one (lowBits {((n-1)//q).bit_length()} (({n}-1)/{q})) (by decide +kernel) (by decide +kernel)")
            args=[v for q in qs for v in (f"v{q}",f"c{q}")]
            lines.extend(["    exact ⟨"+", ".join(args+["True.intro"])+"⟩",""])
        done.add(n)
    ns=list(dict.fromkeys(map(int,[row["root"]]+row["primes"])))
    for v in ns: prove(v)
    lines.extend(["theorem original_primes : "+" ∧ ".join("Nat.Prime "+str(v) for v in ns)+" :=",
                  "  ⟨"+", ".join("v"+str(v) for v in ns)+"⟩","",
                  "#print axioms original_primes","end A154258.Positive"+ident,""])
    return "\n".join(lines),len(done)

if __name__=="__main__":
    row=next(v for v in json.loads(pathlib.Path(sys.argv[1]).read_text()) if v["id"]==sys.argv[2])
    source,count=make(row)
    pathlib.Path(sys.argv[3]).write_text(source)
    print("Full Lucas certificate nodes",count,"for",row["id"],flush=True)
