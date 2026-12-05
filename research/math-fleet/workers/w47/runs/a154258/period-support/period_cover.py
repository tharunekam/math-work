"""Seek a residue cover using the odd prime divisors of a chosen Fibonacci number."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from random import Random
import json
import subprocess
import tempfile


def samples(period, parity, size):
    rng = Random(47)
    seen = set()
    points = []
    while len(points) < size:
        s, t = rng.randrange(2,period+2), rng.randrange(2,period+2)
        a, b = s%3!=0, t%3!=0
        if (a or b) and int(a==b)==parity and (s,t) not in seen:
            seen.add((s,t))
            points.append((s,t))
    return points


def matrix_for(q, period, pairs):
    fib = [0,1]
    for _ in range(period):
        fib.append((fib[-2]+fib[-1])%q)
    assert fib[period:period+2] == [0,1]
    nums = [(fib[s%period]+fib[t%period]**2)%q for s,t in pairs]
    labels = sorted(set(nums))
    index = {v:i for i,v in enumerate(labels)}
    return labels,[index[v] for v in nums]


def compile_solver(original, exe):
    prefix = original.read_text().split("int main(int argc,char**argv){")[0]
    assert "if(search(child,next,depth+1))return true;" in prefix
    prefix = prefix.replace("bool search(", "vector<int> chosen;\nbool search(")
    prefix = prefix.replace("if(search(child,next,depth+1))return true;",
                            "if(search(child,next,depth+1)){chosen[j]=r;return true;}")
    src=exe.with_suffix(".cpp")
    src.write_text(prefix + """
int main() {
    unsigned n, q;
    if (!(cin>>n>>q) || n<1 || n>8192 || q<1) return 2;
    for (unsigned j=0;j<q;++j) {
        unsigned m;
        if(!(cin>>m)||m<1||m>n) return 2;
        primes.push_back(m);
        Row row(n);
        for(auto &v:row) if(!(cin>>v)||v>=m) return 2;
        residues.push_back(move(row));
    }
    vector<int> alive(n),remaining(q);
    iota(alive.begin(),alive.end(),0);
    iota(remaining.begin(),remaining.end(),0);
    chosen.assign(q,0);
    weighted_iters=32;
    bool found=search(alive,remaining,0);
    cout<<found<<' '<<nodes<<' '<<capacity_cuts<<'\\n';
    if(found){for(auto r:chosen)cout<<r<<' '; cout<<'\\n';}
}
""")
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("solver_source",type=Path)
    p.add_argument("factorizations",type=Path)
    p.add_argument("directory",type=Path)
    p.add_argument("indices",nargs="+",type=int)
    args=p.parse_args()
    factors=json.loads(args.factorizations.read_text())
    args.directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.directory) as tmp:
        exe=Path(tmp)/"partition"
        compile_solver(args.solver_source,exe)
        for idx in args.indices:
            period=2*idx
            primes=factors[str(idx)]
            for par in (0,1):
                points=samples(period,par,8192)
                lines=[f"{len(points)} {len(primes)}"]
                tables=[]
                for q in primes:
                    labels, row=matrix_for(q,period,points)
                    tables.append(labels)
                    lines.append(str(len(labels))+" "+" ".join(map(str,row)))
                matrix="\n".join(lines)+"\n"
                result=subprocess.check_output([str(exe)],input=matrix,text=True).splitlines()
                cover,nodes,cuts=map(int,result[0].split())
                out={"half_period":idx,"period":period,"parity":par,"seed":47,
                     "points":len(points),"factors":primes,"input_sha256":sha256(matrix.encode()).hexdigest(),
                     "sample_cover":bool(cover),"nodes":nodes,"cuts":cuts}
                if cover:
                    residues=[a[int(r)] for a,r in zip(tables,result[1].split(),strict=True)]
                    out["residues"]=residues
                (args.directory/f"cover-{idx}-{par}.json").write_text(json.dumps(out,indent=2)+"\n")
                print(idx,par,len(primes),cover,nodes,cuts,flush=True)


if __name__=="__main__":
    main()
