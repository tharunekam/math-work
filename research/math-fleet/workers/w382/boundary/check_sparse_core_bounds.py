"""Prove sparse population-21 exclusions from fixed physical subsets in the right half."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil

from check_three_sites import HERE, CENSUS
from forward_tables import lookup
from native_project import configure
from rank20_kernel import restore_twenty, score_twenty

SPACE = "Erdos142Interval90.FixedRightCore"
RANK = "Erdos142Interval90.TwentyScore.weight"
PARTS = 8


def shared_imports(build, prior, executable):
    stock, compiler, restore = configure(build, prior, executable)
    folders = [HERE, CENSUS] + [HERE.parent/d for d in
        ("lean", "extrema", "forest", "unit", "halves", "joins", "affine")]
    copied = set()
    def stage(name):
        if name in copied or name in stock.BASE or name == "Std":
            return
        source = next(p/(name+".lean") for p in folders if (p/(name+".lean")).is_file())
        shutil.copyfile(source, build/source.name)
        copied.add(name)
        for dep in stock.imports(source):
            stage(dep)
    stage("ImplicitMatrix")
    restore("ImplicitMatrix")
    cap = restore_twenty(build, compiler)
    for name in ("AnchoredMatrix", "TwentyScore", "FixedRightCore"):
        shutil.copyfile(HERE/(name+".lean"), build/(name+".lean"))
        stock.kernel(build, name)
    return stock, compiler, cap


def coordinates():
    result = []
    for start in range(45):
        for step in range(1, 30):
            points = [start+j*step for j in range(4)]
            if points[-1] >= 90:
                continue
            left = [p for p in points if p<45]
            right = sum(1<<(p-45) for p in points if p>=45)
            req = sum(1<<p for p in points[1:])
            result.append((left[1] if len(left)>1 else None, right, req, 1<<start, start, step))
    return result


def merge(groups, prefix):
    body = []
    def tree(rows):
        if len(rows)==1:
            return rows[0]
        k = len(rows)//2
        left, lp = tree(rows[:k])
        right, rp = tree(rows[k:])
        words = prefix + str(len(body)//2)
        fact = words + "Bound"
        body.extend([f"def {words} := {left} ++ {right}",
                     f"theorem {fact} : BoundedWords {words} := bounded_append {lp} {rp}"])
        return words, fact
    return (*tree(groups), body)


def check(build, prior, executable, part):
    assert 0 <= part < PARTS
    stock, compiler, cap = shared_imports(build, prior, executable)
    def kernel(name, deps, namespace, lines):
        header = ["import "+d for d in deps] + ["", "namespace "+namespace,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CrossingMatrix",
            "open "+SPACE, "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
        (build/(name+".lean")).write_text("\n".join(header+lines+["", "end "+namespace, ""]),
                                          encoding="utf-8", newline="\n")
        stock.kernel(build, name)
        return name

    original = json.loads((HERE/"matrix/sparse-central-tails.json").read_bytes())
    tails = [r for r in original if r["words"]]
    assert len(tails) == 446 and sum(map(lambda r:len(r["words"]), tails)) == 1303
    lo, hi = len(tails)*part//PARTS, len(tails)*(part+1)//PARTS
    supplied = json.loads((HERE/"matrix/sparse-central-cores.json").read_bytes())["catalog"]
    assert len(supplied) == 599
    families = defaultdict(list)
    for i,r in enumerate(supplied):
        words=r["words"]
        assert words and all(w>>12 == words[0]>>12 for w in words)
        families[words[0]>>12].append((i,r))
    geo = coordinates()
    pages = []
    gspace = SPACE+".Geometry"
    for first in range(0,len(geo),32):
        lines = []
        for _,_,req,exc,a,d in geo[first:first+32]:
            lines.append(f"def r{a}_{d} := (backwards 90 {a} {d} (by decide) (by decide)).cached "
                         f"{req} {exc} (by decide +kernel)")
        pages.append(kernel(f"FixedGeometry{first//32:03}", ["FixedRightCore"], gspace, lines))
    base = kernel("FixedGeometry", pages, gspace, [])
    done = []
    tail_groups = []
    modules = []
    audited = []
    for entry in tails[lo:hi]:
        blocks = families[entry["tail"]]
        assert sorted(w for _,r in blocks for w in r["words"]) == entry["words"]
        cases = []
        source_modules = []
        for i, r in blocks:
            core, expected, words = r["core"], r["nodes"], r["words"]
            assert core < 2**45 and all(w.bit_count()==21 and w & core == core for w in words)
            space=SPACE+f".C{i}"
            stem=f"FixedCase{i:03}"
            rules = [[] for _ in range(45)]
            initial = []
            for trigger,right,required,excluded,a,d in geo:
                if right & core == right:
                    row=(required,excluded,f"Geometry.r{a}_{d}")
                    (initial if trigger is None else rules[trigger]).append(row)
            seed=core<<45
            initial_bans=0
            for req,excluded,_ in initial:
                assert seed & req == req
                initial_bans |= excluded
            lines = ["def initial : List (ForwardCapped.Rule 90) := ["+",".join(x[2] for x in initial)+"]"]
            expr=[]
            for j, rows in enumerate(rules):
                if not rows:
                    expr.append("[]")
                    continue
                name=f"rulesAt{j}"
                lines.append(f"private def {name} : List (ForwardCapped.Rule 90) := ["+",".join(x[2] for x in rows)+"]")
                expr.append(name)
            lines.append("def rules (j : Nat) : List (ForwardCapped.Rule 90) := if j<45 then "+lookup("j",expr)+" else []")
            root=kernel(stem+"Data",[base],space,lines)
            def visit(n,prior_word,banned,need):
                if not need:
                    raise ValueError(f"physical survivor for {core}: {prior_word}")
                available=((1<<n)-1) & ~banned
                if score_twenty(n,available,cap)<need:
                    return 1,None
                j=n-1
                children=[(j,prior_word,banned,need)]
                if not (banned>>j)&1:
                    next_word=prior_word | (1<<j)
                    cuts=banned
                    for req,exc,_ in rules[j]:
                        if next_word & req == req:
                            cuts |= exc
                    children.append((j,next_word,cuts,need-1))
                size=1
                traces=[]
                for child in children:
                    added,trace=visit(*child)
                    size+=added
                    traces.append((child,trace))
                return size,(traces if size>128 else None)
            start=(45,seed,initial_bans,20)
            nodes,trace=visit(*start)
            assert nodes == expected
            ground=[]
            joins=[]
            def prop(state):
                n,w,b,k=state
                return f"possible {RANK} rules single (fun _ => []) {n} {w} {b} {k} 1 = false"
            def emit(state,children):
                if children is None:
                    h=f"g{len(ground)}"
                    ground.append(f"theorem {h} : {prop(state)} := by decide +kernel")
                    return h
                hs=[emit(c,t) for c,t in children]
                n,w,b,k=state
                args=(f"(score := {RANK}) (internal := rules) (e := single) (rows := fun _ => []) "
                      f"(n := {n-1}) (prior := {w}) (banned := {b}) (k := {k-1}) (candidates := 1)")
                proof=(f"no_split {args} {hs[0]} {hs[1]}" if len(hs)==2 else
                       f"no_blocked {args} (by decide +kernel) {hs[0]}")
                h=f"j{len(joins)}"
                joins.append(f"private theorem {h} : {prop(state)} := {proof}")
                return h
            final=emit(start,trace)
            def page(first):
                return kernel(stem+f"Ground{first//16:03}",[root],space,ground[first:first+16])
            with ThreadPoolExecutor(max_workers=2) as pool:
                pieces=list(pool.map(page,range(0,len(ground),16)))
            end=kernel(stem+"Bound",pieces,space,joins+[f"theorem excluded : Excludes {core} :=",
                f"  of_search rules initial {core} (by decide) {final}", f"def words : List Nat := {words}",
                "theorem bound : BoundedWords words := bounded_of_core excluded (by decide +kernel)"])
            cases.append((space+".words",space+".bound"))
            source_modules.append(end)
            audited.append((end,space+".excluded"))
            done.append(dict(index=i,core=core,words=len(words),states=nodes,ground=len(ground),joins=len(joins)))
        space=SPACE+f".T{entry['tail']}"
        seq, proved, lines=merge(cases,"group")
        lines += [f"def words : List Nat := {entry['words']}",
                  f"theorem bound : BoundedWords words := bounded_subset (b:={seq}) (by decide +kernel) {proved}"]
        modules.append(kernel(f"FixedTail{entry['tail']}",source_modules,space,lines))
        tail_groups.append((space+".words",space+".bound"))
    seq,proved,lines=merge(tail_groups,"group")
    space=SPACE+f".Part{part}"
    module=kernel(f"FixedPart{part}",modules,space,lines+[f"def words := {seq}",
        f"theorem bound : BoundedWords words := {proved}"])
    ax=stock.audit(build,f"FixedPart{part}Audit",audited+[(module,space+".bound")])
    rec=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],part=part,
        first_tail=lo,stop_tail=hi,physical_words=sum(x["words"] for x in done),proofs=done,
        compiler=compiler,axioms=ax,exit_status=0)
    (build/f"fixed-part-{part}.json").write_text(json.dumps(rec,indent=2)+"\n")
    print(json.dumps(rec),flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("build",type=Path)
    parser.add_argument("prior",type=Path)
    parser.add_argument("executable",type=Path)
    parser.add_argument("part",type=int)
    args=parser.parse_args()
    check(args.build.resolve(),args.prior.resolve(),args.executable.resolve(),args.part)
