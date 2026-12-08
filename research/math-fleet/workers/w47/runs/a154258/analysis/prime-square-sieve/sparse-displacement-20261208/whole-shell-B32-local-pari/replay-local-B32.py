"""Re-import the complete PARI proof vectors and reconstruct the original Fibonacci witnesses."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

def digest(data):
    return hashlib.sha256(data).hexdigest()

def gp_vector(node):
    if isinstance(node, list):
        return "[" + ",".join(map(gp_vector, node)) + "]"
    if not isinstance(node, str) or not re.fullmatch("-?(0|[1-9][0-9]*)", node):
        raise ValueError("invalid PARI integer")
    return node

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--gp", default=shutil.which("gp"))
    parser.add_argument("--data")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    root_dir = args.source / "complete-prime-square-B32-candidates"
    manifest = json.loads((root_dir / "manifest.json").read_bytes())
    groups = [g for part in manifest["blocks"] for g in json.loads((root_dir / part).read_bytes())]
    root = manifest["root"]
    m, k = int(root["m"]), int(root["k"])
    assert root["B"] == 32 and k % 2 and 0 < k < 2**root["a"] and m == k*2**root["a"]+1
    assert pow(root["w"], (m-1)//2, m) == m-1
    assert len(groups) == len({g["p"] for g in groups}) == 1433
    argv = [str(Path(args.gp).resolve()), "-fq", "-s", "64M", "-D", "parisizemax=1G"]
    if args.data:
        argv.extend(["-D", "datadir=" + str(Path(args.data).resolve())])
    version = subprocess.run([argv[0], "--version"], capture_output=True, check=True)
    def validate(path):
        data = path.read_bytes()
        rows = json.loads(data)
        lines = []; indices = []; links = 0
        for row in rows:
            idx = row["index"]
            p, displacement = int(row["prime"]), int(row["displacement"])
            assert 0 <= idx < len(groups) and groups[idx]["p"] == str(p) and groups[idx]["D"] == str(displacement)
            assert p == m*m-displacement and displacement % 2 == 0 and displacement != 0 and p > 2
            steps = row["steps"]
            assert steps and steps[0][0] == str(p)
            lines.append(f'if(primecertisvalid({gp_vector(steps)}),print("CERT_OK {idx}"),error("invalid certificate {idx}"))')
            indices.append(idx); links += len(steps)
        proc = subprocess.run(argv, input=("\n".join(lines)+"\nquit\n").encode(), capture_output=True, check=True,timeout=1800)
        expected = "".join(f"CERT_OK {idx}\n" for idx in indices).encode()
        if proc.stdout != expected or proc.stderr:
            raise ValueError((path.name, proc.stdout[-400:], proc.stderr[-400:]))
        return (path.name, digest(data), indices, links, proc.stdout.decode())
    files = sorted(args.certificates.glob("block-*.json"))
    if len(files) != 90:
        raise ValueError(f"expected 90 certificate blocks, found {len(files)}")
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        blocks = list(executor.map(validate, files))
    indices = [i for _,_,ids,_,_ in blocks for i in ids]
    assert sorted(indices) == list(range(1433))
    print("PARI revalidated", len(indices), "entire elliptic primality certificates", flush=True)
    D = [int(g["D"]) for g in groups]
    hi = 2*m+max(D); fib = [0,1]
    while fib[-1] <= hi:
        fib.append(fib[-1]+fib[-2])
    pool = {}; pairs = 0
    for j in range(2, len(fib)):
        y = fib[j]**2
        if 1+y > hi: break
        for i in range(2,len(fib)):
            u = fib[i]+y
            if u > hi: break
            if not (fib[i]%2 or fib[j]%2): continue
            if u <= 2*m: pairs += 1
            pool.setdefault(u, (i,j))
    domain = {u:ij for u,ij in pool.items() if u <= 2*m}
    assert len(domain) == 55279 and pairs == 55514
    remaining = set(domain); witnesses = {}
    for idx, displacement in enumerate(D):
        count = 0; p = int(groups[idx]["p"])
        for u in list(remaining):
            alt = pool.get(u+displacement)
            if alt is None: continue
            i,j = domain[u]; s,t = alt; n=m*m+u
            assert min(i,j,s,t) >= 2 and m*m < n < (m+1)**2 and n>450
            assert (fib[i]%2 or fib[j]%2) and (fib[s]%2 or fib[t]%2)
            assert n==m*m+fib[i]+fib[j]**2==p+fib[s]+fib[t]**2
            witnesses[u] = (i,j,s,t,idx)
            remaining.remove(u); count+=1
        assert count == groups[idx]["count"]
    assert not remaining and len(witnesses) == 55279
    witness_hash=hashlib.sha256()
    for u in sorted(witnesses):
        witness_hash.update((",".join(map(str,(u,*witnesses[u])))+"\n").encode())
    receipt={"root":str(m),"eligible_distinct_inputs":len(domain),"eligible_given_index_pairs":pairs,
             "certified_distinct_residual_primes":len(indices),"covered_distinct_inputs":len(witnesses),
             "uncovered":len(remaining),"raw_elliptic_steps":sum(b[3] for b in blocks),
             "witness_table_sha256":witness_hash.hexdigest(),"pari_version":(version.stdout+version.stderr).decode().strip(),
             "command":argv,"verification":"PARI primecertisvalid for each original unmodified GP vector, followed by full Fibonacci-domain enumeration and exact integer witness checks",
             "script_sha256":digest(Path(__file__).read_bytes()),"candidate_manifest_sha256":digest((root_dir/"manifest.json").read_bytes()),
             "blocks":[{"name":b[0],"sha256":b[1],"primes":len(b[2]),"steps":b[3]} for b in blocks],"exit":0}
    args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
    args.receipt.with_suffix(".stdout.txt").write_text("".join(b[4] for b in blocks))
    print("H2 finite shell covered",len(witnesses),"/",len(domain),"eligible inputs;",pairs,"index pairs;",receipt["raw_elliptic_steps"],"elliptic steps;",witness_hash.hexdigest(), flush=True)

if __name__ == "__main__":
    run()
