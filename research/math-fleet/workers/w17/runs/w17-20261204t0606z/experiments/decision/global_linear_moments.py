#!/usr/bin/env python3
"""A global linear relaxation with shared moments; no PSD, rank-one or UNSAT certificate is assumed."""
import argparse, hashlib, json, math, multiprocessing as mp, re, time
from fractions import Fraction as F
from lazy_global_residual import ALL,N,E,V,Z,bits,plus,mass,init
def q(i,j):return "q%d_%d"%(min(i,j),max(i,j))
def qm(i,S):return plus(q(i,j) for j in bits(S))
def model(z,names):
    log=z("(set-option :pp.decimal false)(get-value ("+" ".join(names)+"))")
    data=re.findall(r"\(((?:w\d+|q\d+_\d+))\s+(\(/ [\d.]+ [\d.]+\)|[\d.]+)\)",log)
    def parse(x):
        if x.startswith("(/ "):
            a,b=x[3:-1].split();return F(a)/F(b)
        return F(x)
    d={k:str(parse(v)) for k,v in data}
    if set(d)!=set(names):raise ValueError("incomplete rational model: "+log[-500:])
    return d
def expr_energy(I,j):
    K=I&N[j]
    e=plus("(* 2 "+q(i,k)+")" for i,k in E if I>>i&1 and I>>k&1)
    return "(- (+ "+e+" "+mass(K)+") (* 2 "+plus(qm(v,I) for v in bits(K))+"))"
def cut(I,j):
    J=ALL^(I|(1<<j));a=expr_energy(I,j);b=expr_energy(J,j)
    return f"(assert (=> (and (<= (* 2 {mass(I)}) 1) (>= (* 2 {mass(I|1<<j)}) 1)) (and (> (* 25 {a}) 1) (> (* 25 (+ {a} {b})) 2))))"
def initial():
    a=init(False)
    def A(x):a.append("(assert "+x+")")
    for i in V:
        for j in V[i:]:
            v=q(i,j);a.append(f"(declare-const {v} Real)")
    for i in V:
        A(f"(= {qm(i,ALL)} w{i})")
        for j in V[i:]:
            v=q(i,j);A(f"(>= {v} 0)");A(f"(<= (* 80 {v}) (* 17 w{i}))")
            if j!=i:A(f"(<= (* 80 {v}) (* 17 w{j}))")
            # (17-80 w_i)(17-80 w_j)>=0; no rank-one assumption is imposed.
            A(f"(>= (+ 289 (* 6400 {v})) (* 1360 (+ w{i} w{j})))")
        for h in [1,2,3,4]:
            A(f"(>= (+ (* 400 {q(i,i)}) {h*h}) (* {40*h} w{i}))")
    inds=[m for m in range(1,65536) if all(not(m&N[i]) for i in bits(m)) and all(m>>i&1 or m&N[i] for i in V)]
    for i in V:
        for I in inds:A(f"(<= (* 5 {qm(i,I)}) (* 2 w{i}))")
        A(f"(<= (* 2 {qm(i,255)}) w{i})")
        A(f"(<= {qm(i,38144)} {qm(i,27136)})")
    A(f"(> (* 50 {plus(q(i,j) for i,j in E)}) 4)")
    return a
def query(send,base,bank,ms):
    try:
        z=Z();z("(set-logic QF_LRA)"+"".join(base)+"".join(cut(I,j) for I,j in sorted(bank)))
        ans=z(f"(set-option :timeout {ms})(check-sat-using (try-for smt {ms}))")
        if ans=="sat":send.send({"answer":ans,"assignment":model(z,["w%d"%i for i in V]+[q(i,j) for i in V for j in V[i:]])})
        else:send.send({"answer":ans,"reason":z("(get-info :reason-unknown)") if ans=="unknown" else None})
    except Exception as e:send.send({"answer":"error","reason":repr(e)})
    finally:send.close()
def sums(v):
    a=[0]*65536
    for m in range(1,65536):
        b=m&-m;a[m]=a[m^b]+v[b.bit_length()-1]
    return a
def separate(assign,bank,batch):
    d={k:F(v) for k,v in assign.items()};den=math.lcm(*(x.denominator for x in d.values()))
    w=[int(d["w%d"%i]*den) for i in V];Q=[[int(d[q(i,j)]*den) for j in V] for i in V]
    rows=[sums(a) for a in Q];M=sums(w);E0=[0]*65536
    for m in range(1,65536):
        b=m&-m;i=b.bit_length()-1;t=m^b;E0[m]=E0[t]+2*rows[i][N[i]&t]
    def e(m,j):
        k=m&N[j];return E0[m]+M[k]-2*sum(rows[v][m] for v in bits(k))
    winners=[None]*16;eligible=bad=0
    for I in range(65536):
        if 2*M[I]>den:continue
        for j in bits(ALL^I):
            if 2*(M[I]+w[j])<den:continue
            eligible+=1;J=ALL^(I|1<<j);x=e(I,j);y=e(J,j)
            score=min(2*(25*x-den),25*(x+y)-2*den)
            if score<=0:
                bad+=1
                if (I,j) in bank:raise ValueError("model violated an asserted rational cut")
                t=(score,I,j,x,y)
                if winners[j] is None or t<winners[j]:winners[j]=t
    out=sorted(t for t in winners if t is not None)[:batch]
    return den,eligible,bad,out
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--rounds",type=int,default=4);ap.add_argument("--timeout",type=int,default=12000);ap.add_argument("--batch",type=int,default=8);args=ap.parse_args()
    ctx=mp.get_context("fork");base=initial();bank=set();report={"method":"global QF_LRA outer relaxation; all exact mask scans, not a full counterexample","base_assertions":sum(s.startswith("(assert ") for s in base),"moment_variables":136,"includes_density":True,"per_query_ms":args.timeout,"target_verified":False,"scans":[]}
    for n in range(args.rounds):
        rd,wr=ctx.Pipe(False);p=ctx.Process(target=query,args=(wr,base,bank,args.timeout));t=time.monotonic();p.start();wr.close()
        if rd.poll(args.timeout/1000+7):
            try:r=rd.recv()
            except EOFError:r={"answer":"error","reason":"solver process returned no result"}
        else:r={"answer":"unknown","reason":"external hard wall-clock limit"}
        p.join(.2)
        if p.is_alive():p.kill();p.join(2)
        rd.close();item={"step":n,"prior_mask_implications":len(bank),"status":r["answer"],"solver_s":round(time.monotonic()-t,3)};report["scans"].append(item)
        if r["answer"]!="sat":item["reason"]=r.get("reason");break
        d=r["assignment"];den,total,bad,found=separate(d,bank,args.batch);item.update(assignment=d,common_denominator=str(den),feasible_pairs=total,violating_pairs=bad,added=[{"mask":I,"pivot":j,"Q":str(F(x,den)),"complement_Q":str(F(y,den))} for score,I,j,x,y in found]);bank.update((I,j) for score,I,j,x,y in found)
        if not bad:break
    report["asserted_or_pending_pairs"]=sorted(bank)
    print(json.dumps(report,indent=2))
if __name__=="__main__":main()
