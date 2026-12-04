#!/usr/bin/env python3
"""Generate and try sound necessary clauses for an unrestricted residual counterexample.
Only UNSAT (with an independent certificate) could exclude the domain. SAT on
any partial bank is a separator seed, not an upstream counterexample.
"""
import argparse, ctypes as C, fractions, itertools, json, re, time
from fractions import Fraction as F
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
ALL=65535
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b
V=list(range(16))
E=[(i,j) for i in V for j in V if i<j and N[i]>>j&1]
def plus(a):
    a=list(a)
    return "0" if not a else a[0] if len(a)==1 else "(+ "+" ".join(a)+")"
def mass(m):return plus("w"+str(i) for i in bits(m))
def energy(m):return plus(f"(* 2 w{i} w{j})" for i,j in E if m>>i&1 and m>>j&1)
def prod(a,b):return f"(* {a} {b})"
def init(add_density):
    clauses=["(declare-const w%d Real)"%i for i in V]
    def A(x):clauses.append("(assert "+x+")")
    for i in V:A(f"(and (>= w{i} 0) (< (* 80 w{i}) 17))")
    A(f"(= {mass(ALL)} 1)");A(f"(<= (* 2 {mass(255)}) 1)");A(f"(<= {mass(38144)} {mass(27136)})")
    for i,j in [(8,9),(11,12),(9,14),(12,15)]:A(f"(> (+ w{i} w{j}) 0)")
    A("(or "+" ".join(f"(> (* 40000 {mass(N[i])}) 13601)" for i in V)+")")
    if add_density:A(f"(> (* 25 {energy(ALL)}) 4)")
    ind=[m for m in range(1,65536) if all(not(m&N[i]) for i in bits(m)) and all(m>>i&1 or m&N[i] for i in V)]
    for m in ind:A(f"(< (* 5 {mass(m)}) 2)")
    cycles=0
    for v in itertools.combinations(V,5):
        m=sum(1<<i for i in v)
        if not all((N[i]&m).bit_count()==2 for i in v):continue
        cycles+=1;bad=sum(1<<i for i in V if (N[i]&m).bit_count()<=1)
        tw=ALL^(m|bad)
        A(f"(> (* 5 (+ (* 13 {mass(bad)}) (* 6 {mass(tw)}))) 2)")
        A("(or "+f"(> (* 20 {mass(ALL^m)}) 1) "+" ".join(f"(< (* 50 w{i}) 9)" for i in v)+")")
    assert len(ind)==30 and cycles==158
    return clauses
def mask_clause(I,j):
    assert not I>>j&1
    J=ALL^(I|1<<j);M=mass(I);jj="w"+str(j)
    a=plus([energy(I),prod(f"(- 1 (* 2 {M}))",mass(I&N[j]))])
    b=plus([energy(J),prod(f"(- (* 2 (+ {M} {jj})) 1)",mass(J&N[j]))])
    return f"(assert (=> (and (<= (* 2 {M}) 1) (>= (* 2 (+ {M} {jj})) 1)) (and (> (* 25 {a}) 1) (> (* 25 (+ {a} {b})) 2))))"
class Z:
    def __init__(self):
        z=self.z=C.CDLL("libz3.so.4");z.Z3_mk_config.restype=C.c_void_p;z.Z3_mk_context.argtypes=[C.c_void_p];z.Z3_mk_context.restype=C.c_void_p;z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];z.Z3_eval_smtlib2_string.restype=C.c_char_p;self.ctx=z.Z3_mk_context(z.Z3_mk_config())
    def __call__(self,s):
        t=self.z.Z3_eval_smtlib2_string(self.ctx,s.encode()).decode().strip()
        if "(error" in t:raise ValueError(t)
        return t
    def model(self):
        self("(set-option :pp.decimal true)(set-option :pp.decimal_precision 30)")
        t=self("(get-value ("+" ".join("w"+str(i) for i in V)+"))")
        d={int(k):v.rstrip("?") for k,v in re.findall(r"\(w(\d+)\s+([\d.]+\??)\)",t)}
        if len(d)!=16:raise ValueError(t)
        return [F(d[i]) for i in V],t
def separate(model,bank,k):
    # All selections are heuristic, but every inserted mask_clause is a valid global necessity.
    w=list(map(float,model));mass0=[0.0]*65536;e0=[0.0]*65536
    for m in range(1,65536):
        b=m&-m;t=m^b;i=b.bit_length()-1;mass0[m]=mass0[t]+w[i];e0[m]=e0[t]+2*w[i]*mass0[N[i]&t]
    best=[]
    for I in range(65536):
        r=0.5-mass0[I]
        if r< -1e-11:continue
        for j in bits(ALL^I):
            if w[j]<r-1e-11 or (I,j) in bank:continue
            J=ALL^(I|1<<j);a=e0[I]+2*r*mass0[N[j]&I];b=e0[J]+2*(w[j]-r)*mass0[N[j]&J]
            score=min(a-0.04,(a+b-0.08)/2)
            if score<-1e-10:best.append((score,I,j,a,b))
    best.sort();out=[];seen=set()
    for row in best:
        score,I,j,a,b=row
        if j in seen:continue
        out.append(row);seen.add(j)
        if len(out)>=k:break
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--rounds",type=int,default=4);ap.add_argument("--timeout",type=int,default=15000);ap.add_argument("--batch",type=int,default=4);ap.add_argument("--density",action="store_true");args=ap.parse_args()
    z=Z();base=init(args.density);z(f"(set-logic QF_NRA)(set-option :timeout {args.timeout})"+"".join(base));bank=set();report={"purpose":"iterative necessary clauses, never a SAT counterexample to full H1","density_included":args.density,"global_residual_base_rows":len(base)-16,"timeout_per_check_ms":args.timeout,"checks":[]}
    for step in range(args.rounds):
        t=time.monotonic();result=z("(check-sat)");row={"step":step,"prior_mask_pairs":len(bank),"answer":result,"elapsed_s":round(time.monotonic()-t,3)};report["checks"].append(row)
        if result!="sat":
            if result=="unknown":row["reason"]=z("(get-info :reason-unknown)")
            break
        w,raw=z.model();row["model_for_separation"]=raw;adds=separate(w,bank,args.batch);row["added"]=[] 
        for score,I,j,a,b in adds:
            bank.add((I,j));z(mask_clause(I,j));row["added"].append({"mask":I,"pivot":j,"approx_Q":a,"approx_Q_complement":b})
        if not adds:break
    report["inserted_pairs"]=sorted(bank);report["target_verified"]=False
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
