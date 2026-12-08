import json, os, pathlib, subprocess, sys
base = pathlib.Path(__file__).resolve().parent
roots = json.loads((base / "proth-roots.json").read_text())
rows = json.loads((base / "nonaxis-candidates.json").read_text())
out = pathlib.Path("result")
out.mkdir(exist_ok=True)
def fib(k):
    a,b=0,1
    for _ in range(k): a,b=b,a+b
    return a
for idx in map(int, sys.argv[1:]):
    m = int(roots[idx]["m"])
    cand = rows[idx]["probable_only"][0]
    p,s,t = int(cand["p"]),cand["s"],cand["t"]
    assert m*m+11 == p+fib(s)+fib(t)**2 and int(cand["v"]) == fib(s)+fib(t)**2
    assert p%2 == 1 and p >= 3 and p != m*m and (fib(s)%2 or fib(t)%2) and s>=2 and t>=2
    write = out / ("certificate-%02d.gp"%idx)
    gp = f'c=primecert({p});if(type(c)=="t_INT" && c==0,error("composite"));if(!primecertisvalid(c),error("invalid ECPP"));write("{write}",c);print("VERIFIED_ECPP_{idx}");quit\n'
    proc=subprocess.run(["gp","-f","-q","-s","512M"],input=gp,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=9600)
    print(proc.stdout, flush=True)
    if proc.returncode or f"VERIFIED_ECPP_{idx}" not in proc.stdout or not write.is_file(): raise ValueError("missing verified certificate")
    verify=f'v=read("{write}");if(!primecertisvalid(v),error("invalid reread"));print("REPLAYED");quit\n'
    second=subprocess.run(["gp","-f","-q","-s","512M"],input=verify,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1200)
    if second.returncode or "REPLAYED" not in second.stdout: raise ValueError(second.stdout)
    (out/("verified-%02d.json"%idx)).write_text(json.dumps({"index":idx,"m":str(m),"p":str(p),"s":s,"t":t,"n":str(m*m+11),"status":"PARI primecert + fresh-process primecertisvalid","exit":0},indent=2))
