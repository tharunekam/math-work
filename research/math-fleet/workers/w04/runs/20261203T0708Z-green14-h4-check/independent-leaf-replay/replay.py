#!/usr/bin/env python3
"""Replay the two Green14 search trees from the exact archived Lean bytes, using ordinary geometric point sets."""
import argparse
import hashlib
import json
import re
import platform
import subprocess
import tempfile
import time
from pathlib import Path

TARGET = "Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4"
SOURCE_SHA = "8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15"
SOURCE_BLOB = "17fb3d1b0eb42446be016e4d8a15c7d5342d22c2"
BOARD = 218
HERE = Path(__file__).resolve().parent

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def source_constant(source, name):
    return int(re.search(rf"^private def {name} : Nat := (0x[0-9a-f]+)$", source, re.M)[1],16)

def verify_encoding(source):
    """Check the link between Lean's packed row numbers and the geometric solver's row/point order."""
    rows=[(a,d) for d in range(1,16) for a in range(BOARD-14*d)]
    row_number=lambda a,d: (d-1)*BOARD+a+14*d
    expected_rails={row_number(a,d) for a,d in rows}
    rail=source_constant(source,"rails")
    require(rail==sum(1<<(4*i) for i in expected_rails),"row-index encoding")
    kernel=source_constant(source,"kernel")
    coeffs={(d-1)*BOARD+t*d for d in range(1,16) for t in range(15)}
    require(kernel==sum(1<<(4*i) for i in coeffs),"kernel coefficients")
    # No carry can cross a 4-bit field under multiplication by any candidate set.
    require(max(sum(start<=x<start+BOARD for x in coeffs)
                for start in range(1-BOARD,max(coeffs)+1))==15,"nibble overflow")
    # Marked rows and candidate-count convolution have identical point incidence.
    for a,d in rows:
        idx=row_number(a,d)
        require({i for i in range(BOARD) if idx-i in coeffs}==
                {a+t*d for t in range(15)},"row incidence")
    table=source_constant(source,"decode")
    decode=lambda x: (table>>(12*(x%6547)))%4096
    require(decode(0)==0 and all(decode(1<<(4*i))==i
                                  for i in expected_rails|set(range(BOARD))),"decoder")
    return len(rows)

def mark_red(state,p):
    red,available=state
    require(p in available and p not in red,"invalid red-point branch")
    removed=set()
    for r in red:
        removed.update([2*r-p,2*p-r])
        if (r+p)%2==0:
            removed.add((r+p)//2)
    return red|{p},(available-removed)|{p}

def extract_leaves(source,p):
    initial=frozenset(range(108))|frozenset(range(p,BOARD))
    require(source_constant(source,"mask"+str(p))==sum(1<<(4*i) for i in initial),"initial mask")
    parent=f"private def t{p}_0 : State := choose (choose ⟨mask{p},0,0,0,0,0⟩ {p}) 217"
    require(parent in source,"root state")
    states={0:mark_red(mark_red((frozenset(),initial),p),217)}
    edges={}
    for n,move,parent,q in re.findall(rf"^private def t{p}_(\d+) : State := (choose|erase) t{p}_(\d+) (\d+)$",source,re.M):
        n,parent,q=map(int,(n,parent,q))
        require(n not in states and (parent,move,q) not in edges and parent<n,"state graph")
        old=states[parent]
        require(q in old[1] and q not in old[0],"redundant or contradictory transition")
        states[n]=mark_red(old,q) if move=="choose" else (old[0],old[1]-{q})
        edges[parent,move,q]=n
    listed={}
    for i,j,k in re.findall(rf"^private theorem c{p}_(\d+) : Closed t{p}_(\d+) :=\n  check_sound 218 t{p}_(\d+) 0 \(by decide \+kernel\)$",source,re.M):
        require(i==j==k and int(i) not in listed,"leaf binding")
        listed[int(i)]=states[int(i)]
    # Reconstruct the proof tree so every advertised leaf is used from the root.
    root=re.search(rf"^private theorem c{p}_0 : Closed t{p}_0 :=\n([^\n]+)",source,re.M)[1]
    tokens=iter(re.findall(r"\(|\)|[^\s()]+",root.replace("(by decide +kernel)","CERT")))
    visited=set()
    used_leaves=set()
    def visit(node):
        require(node not in visited,"reused root edge");visited.add(node)
        op=next(tokens)
        if op!="(":
            require(op==f"c{p}_{node}" and node in listed,"terminal linkage")
            used_leaves.add(node);return
        name=next(tokens);require(next(tokens)==f"t{p}_{node}","state linkage")
        if name=="splitClosed":
            q=int(next(tokens))
            visit(edges[node,"choose",q]);visit(edges[node,"erase",q])
        else:
            require(name=="forceClosed","unexpected proof constructor")
            a,d,q=map(int,(next(tokens),next(tokens),next(tokens)))
            require(1<=d<=15 and a+14*d<BOARD and next(tokens)=="CERT","forced row")
            require([a+t*d for t in range(15) if a+t*d in states[node][1]]==[q],"invalid forced singleton")
            visit(edges[node,"choose",q])
        require(next(tokens)==")","unbalanced proof")
    visit(0)
    require(next(tokens,None) is None and visited==set(states) and used_leaves==set(listed),"unmatched nodes")
    return sorted(listed.items())

def words(points):
    return [sum(1<<(p%64) for p in points if p//64==block) for block in range(4)]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--source",type=Path,default=HERE.parent/"green14-check"/"proofs"/(TARGET+".lean"))
    ap.add_argument("--result",type=Path,default=HERE/"result.json")
    ap.add_argument("--rows",type=Path,default=HERE/"leaves.tsv")
    ap.add_argument("--sample",action="store_true",help="Use first, middle and last exact leaf in each board")
    ap.add_argument("--seconds",type=int,default=300)
    ap.add_argument("--nodes",type=int,default=180_000_000)
    ap.add_argument("--progress",type=Path,help="Optional temporary table of completed leaf records for live readback")
    opts=ap.parse_args()
    raw=opts.source.read_bytes()
    require(sha256(raw)==SOURCE_SHA and len(raw)==524025,"proof source mismatch")
    require(hashlib.sha1(b"blob 524025\0"+raw).hexdigest()==SOURCE_BLOB,"Git blob mismatch")
    s=raw.decode(); nrows=verify_encoding(s)
    jobs=[]; expected_by_board={}
    for p,n in ((117,661),(118,924)):
        leafs=extract_leaves(s,p)
        require(len(leafs)==n,"incomplete source leaf inventory")
        expected_by_board[p]=n
        if opts.sample: leafs=[leafs[0],leafs[n//2],leafs[-1]]
        for i,(red,possible) in leafs:
            jobs.append((p,i,*words(red),*words(possible)))
    payload="".join(" ".join(map(str,j))+"\n" for j in jobs).encode()
    cpp=HERE/"search.cpp"
    flags=["-std=c++20","-O2"]
    if platform.machine().lower() in {"x86_64","amd64"}:
        flags.append("-mpopcnt")
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="w04-geometric-replay-") as tmp:
        exe=Path(tmp)/"search"
        subprocess.run(["g++",*flags,str(cpp),"-o",str(exe)],check=True,timeout=30)
        progress=opts.progress or Path(tmp)/"progress.tsv"
        with progress.open("wb") as log:
            try:
                out=subprocess.run(["nice","-n","15",str(exe),str(opts.nodes)],input=payload,
                                   stdout=log,stderr=subprocess.PIPE,check=False,timeout=opts.seconds)
                termination=f"exit_{out.returncode}"
                require(out.returncode==0,"search error: "+out.stderr.decode(errors="replace")[:200])
            except subprocess.TimeoutExpired:
                termination="wall_timeout"
        output=progress.read_bytes()
    cols="first_red leaf status nodes splits forces conflicts max_action_depth"
    rows=[l.split() for l in output.decode().splitlines()]
    closed=[]
    for i,line in enumerate(rows):
        require(len(line)==8 and tuple(map(int,line[:2]))==jobs[i][:2],"result identity")
        if line[2]=="closed":
            n,split,force,conf,depth=map(int,line[3:])
            require(n==split+force+conf and conf==split+1 and depth<218,"inconsistent closure counts")
            closed.append(line)
    complete=len(closed)==len(jobs) and termination=="exit_0"
    text=cols.replace(" ","\t")+"\n"+"".join("\t".join(x)+"\n" for x in rows)
    opts.rows.write_text(text)
    grouped={}
    for p in expected_by_board:
        xs=[x for x in closed if int(x[0])==p]
        grouped[str(p)]={"source_leaves":expected_by_board[p],"closed":len(xs),
                         **{key:sum(int(x[i]) for x in xs) for i,key in [(3,"nodes"),(4,"splits"),(5,"forces"),(6,"conflicts")]},
                         "max_action_depth":max((int(x[7]) for x in xs),default=None)}
    report={"reviewer":"/root/publication_audit","target":TARGET,"proof_sha256":SOURCE_SHA,
            "proof_git_blob":SOURCE_BLOB,"proof_bytes":len(raw),"expected_source_leaves":1585,
            "progression_rows":nrows,"requested_leaves":len(jobs),"closed_leaves":len(closed),
            "mode":"six_leaf_pilot" if opts.sample else "all_source_leaves",
            "status":("sample_closed" if opts.sample else "all_residual_leaves_closed") if complete else "incomplete",
            "termination":termination,"by_first_red":grouped,"leaf_input_sha256":sha256(payload),
            "leaf_table_file":opts.rows.name,"leaf_table_sha256":sha256(text.encode()),
            "python_sha256":sha256(Path(__file__).read_bytes()),"native_source_sha256":sha256(cpp.read_bytes()),
            "bounds":{"wall_seconds":opts.seconds,"split_force_conflict_nodes":opts.nodes,"leaf_fuel":218,"search_threads":1,"nice":15},
            "elapsed_seconds":round(time.monotonic()-start,3),"kernel_verdict":None,
            "method":"Extract every referenced check_sound 218 leaf from the SHA-bound source. Traverse its choose/erase ancestry using ordinary point sets; check all explicit forcing rows. On each residual position enumerate the 1590 geometric 15-term APs, discarding those already containing a selected red point. Choose the first shortest remaining row in increasing d, then a; force a singleton, otherwise branch on its smallest candidate. Adding red rules out the three geometric red-triple completions. An empty candidate intersection is a contradiction. Enumerate both arms of every split using at most 218 actions per path.",
            "scope":"Independent finite search on the exact H4 leaf states. This program does not run Lean and supplies neither kernel acceptance nor mathematical publication credit."}
    opts.result.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:report[k] for k in ["mode","status","closed_leaves","by_first_red","elapsed_seconds"]}),flush=True)
    return 0 if complete else 1

if __name__=="__main__":
    raise SystemExit(main())
