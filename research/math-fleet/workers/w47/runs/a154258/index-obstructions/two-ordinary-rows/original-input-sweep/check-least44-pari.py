"""Replay all lower-index composite witnesses and both elliptic primality certificates."""
import json
import pathlib
import subprocess
import sys

def gp(command):
    result = subprocess.run(["gp", "-s", "536870912", "-fq"], input=command+"\nquit\n", text=True,
                            capture_output=True, timeout=1800)
    if result.returncode or result.stderr.strip():
        raise RuntimeError((result.returncode,result.stderr,result.stdout))
    return result.stdout.strip()

def check(packet, ordinal):
    n, p = int(packet["n"]), int(packet["p"])
    s, t = packet["s"], packet["t"]
    fib = [0,1]
    while fib[-1]**2<n or len(fib)<=s:
        fib.append(fib[-1]+fib[-2])
    assert n==p+fib[s]+fib[t]**2 and p%2==1 and min(s,t)>=2 and (fib[s]%2 or fib[t]%2)
    stop = next(u for u in range(2,len(fib)) if fib[u]**2>=n)
    assert stop==packet["first_impossible_square_index"]
    expected = {(v,u) for v in range(2,s) for u in range(2,stop)
                if (fib[v]%2 or fib[u]%2) and (n-fib[v]-fib[u]**2)>2
                and (n-fib[v]-fib[u]**2)%2}
    seen=set()
    for v,u,method,a in packet["earlier"]:
        assert (v,u) in expected and (v,u) not in seen
        z=n-fib[v]-fib[u]**2
        if method=="divisor": assert 1<a<z and z%a==0
        elif method=="fermat": assert 1<a<z and pow(a,z-1,z)!=1
        else: raise ValueError(method)
        seen.add((v,u))
    assert seen==expected
    cert=gp(f"print(primecert({p}))")
    assert cert not in ("","0")
    path=pathlib.Path(f"prime-{ordinal}.gp");path.write_text(cert+"\n")
    assert gp(f'c=read("{path}");print(primecertisvalid(c));print(if(type(c)=="t_INT",c,c[1][1]))')==f"1\n{p}"
    print(json.dumps({"n":str(n),"p":str(p),"least_ordinary":s,"squared":t,"earlier_composites":len(expected),"certfile":str(path)}),flush=True)
    print(cert,flush=True)

print(gp('print(version())'),flush=True)
for ordinal,packet in enumerate(json.loads(pathlib.Path(sys.argv[1]).read_text())):
    check(packet,ordinal)
