"""Kernel-check actual batches of dense right halves against all left selections."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from check_three_sites import HERE,CENSUS,balanced
from forward_tables import lookup
from native_project import configure


def run(build, prior, exe, right, class_key=None):
    assert right in (14,21,22)
    use_twenty = class_key is not None
    if use_twenty:
        assert right == 21 and class_key == 1461
        from rank20_kernel import restore_twenty, score_twenty, word_pages
        case = json.loads((HERE/f"matrix/rank20-class{class_key}.json").read_bytes())
        assert len(case["words"]) == len(set(case["words"])) == 8446
        assert all(w % 4096 == class_key for w in case["words"])
        records = [case]
    elif right==14:
        tails=sorted(map(int,json.loads((CENSUS/"tail14-full-fibres.json").read_bytes())))
        report=json.loads((HERE/"matrix/extremal14-twelve.json").read_bytes())
        records=[dict(right=14,words=tails,demand=19,report=report)]
        subprocess.run([sys.executable,str(CENSUS/"check_mask_capacity.py"),str(build),str(prior),str(exe),"12"],check=True)
    else:
        records=json.loads((HERE/"matrix/ordinary-score-examples.json").read_bytes())
    stock,version,restore=configure(build,prior,exe)
    folders=[HERE,CENSUS]+[HERE.parent/k for k in ("lean","forest","unit","extrema","affine","joins","halves")]
    copied=set()
    def copy(module):
        if module=="Std" or module in stock.BASE or module in copied:
            return
        copied.add(module)
        name=module+".lean"
        origin=next(d/name for d in folders if (d/name).is_file())
        shutil.copyfile(origin,build/name)
        for child in stock.imports(origin):
            copy(child)
    dependency="PrefixMatrix" if right==14 else "ImplicitMatrix"
    copy(dependency)
    restore(dependency)
    if use_twenty:
        cap20 = restore_twenty(build, version)
        shutil.copyfile(HERE/"TwentyScore.lean", build/"TwentyScore.lean")
        stock.kernel(build, "TwentyScore")
        shutil.copyfile(HERE/"AnchoredMatrix.lean", build/"AnchoredMatrix.lean")
        stock.kernel(build, "AnchoredMatrix")
    if right==14:
        shutil.copyfile(HERE/"TwelveScore.lean",build/"TwelveScore.lean")
        stock.kernel(build,"TwelveScore")
        small=bytearray(4096)
        for m in range(4096):
            if not any(m & (m>>d) & (m>>(2*d)) & (m>>(3*d)) for d in (1,2,3)):
                small[m]=m.bit_count()
        for j in range(12):
            for m in range(4096):
                if (m>>j)&1:
                    small[m]=max(small[m],small[m^(1<<j)])
        assert hashlib.sha256(small).hexdigest()=="b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1"

    def kernel(name,deps,space,lines):
        text=["import "+d for d in deps]+["","namespace "+space,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CrossingMatrix",
            "set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]+lines+["","end "+space,""]
        (build/(name+".lean")).write_text("\n".join(text),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    results=[]
    sizes = [len(records[0]["words"])] if use_twenty else ([12] if right==14 else [1,8,32,128])
    for size in sizes:
        example=next(v for v in records if v["right"]==right and len(v["words"])==size)
        words=example["words"]
        assert all(w<2**45 and w.bit_count()==right and
                   not any(w & (w>>d) & (w>>(2*d)) & (w>>(3*d)) for d in range(1,15)) for w in words)
        target=19 if right==14 else 41-right
        assert target==example["demand"]
        stem=f"PhysicalR{right}N{size}"
        if use_twenty:
            stem += f"Class{class_key}"
        space="Erdos142Interval90.CrossingMatrix."+stem
        table=[sum(((w>>j)&1)<<i for i,w in enumerate(words)) for j in range(45)]
        universe=2**size-1
        columns=lookup("j",[hex(v) for v in table])
        lines=[f"def enc : Encoding := ⟨{size},{hex(universe)},fun j => {columns}⟩"]
        fixed = sum((1<<j) for j,column in enumerate(table) if column == universe) if use_twenty else 0
        seed = fixed << 45
        if use_twenty:
            assert fixed == class_key
            lines.extend(word_pages(words, right, fixed))
        else:
            lines.extend(["def originalWords : List Nat := "+str(words),
                "theorem verified : enc.verify 0 originalWords = true := by decide +kernel",
                f"theorem populations : originalWords.all (fun w => decide (count w.testBit 0 45 = {right})) = true := by decide +kernel"])
        reverse=[[] for _ in range(45)]
        crossing=[[] for _ in range(45)]
        rterms=[[] for _ in range(45)]
        cterms=[[] for _ in range(45)]
        scope_width = 90 if use_twenty else 45
        roots = []
        root_terms = []
        initial_bans = 0
        fixed_rows = 0
        for start in range(45):
            for step in range(1,30):
                pts=[start+j*step for j in range(4)]
                if pts[-1] >= 90:
                    continue
                blocked = universe
                for p in pts:
                    if p >= 45:
                        blocked &= table[p-45]
                if not blocked:
                    continue
                if pts[-1] < 45 or (use_twenty and blocked == universe):
                    required = sum(1<<p for p in pts[1:])
                    excluded = 1<<start
                    rule = (f"(backwards {scope_width} {start} {step} (by decide) (by decide)).cached "
                            f"{required} {excluded} (by decide +kernel)")
                    if pts[-1] >= 45:
                        fixed_rows += 1
                    if pts[1] < 45:
                        reverse[pts[1]].append((required,excluded))
                        rterms[pts[1]].append(rule)
                    else:
                        assert required & seed == required
                        roots.append((required,excluded))
                        root_terms.append(rule)
                        initial_bans |= excluded
                else:
                    required=sum(1<<p for p in pts if p<45)
                    crossing[start].append((required,blocked))
                    cterms[start].append(f"(Row.cut ⟨{start},{step},by decide,by decide⟩ enc "
                                          f"{required} {hex(blocked)} (by decide +kernel) (by decide +kernel))")
        if use_twenty:
            lines.append("def initialRules : List (ForwardCapped.Rule 90) := ["+",\n".join(root_terms)+"]")
        for name,typ,terms in [("rev",f"ForwardCapped.Rule {scope_width}",rterms),("cross","Cut enc",cterms)]:
            labels=[]
            for j,selves in enumerate(terms):
                if selves:
                    label=f"{name}At{j}"
                    lines.append(f"private def {label} : List ({typ}) := ["+",\n".join(selves)+"]")
                    labels.append(label)
                else:
                    labels.append("[]")
            lines.append(f"def {name} (p : Nat) : List ({typ}) := if p < 45 then "+lookup("p",labels)+" else []")
        if right==14:
            lines += ["theorem completeTail : Erdos142Interval90.TruthColumns.validMasks 23 14 = "
                      "Erdos142Interval90.TwoBlockCensus.listed originalWords := by decide +kernel"]
        deps=[dependency]+(["TwelveScore"] if right==14 else [])
        if use_twenty:
            deps.extend(["TwentyScore", "AnchoredMatrix"])
        base=kernel(stem+"Base",deps,space,lines)
        score="Erdos142Interval90.TwelveScore.weight" if right==14 else "availableCount"
        valid_score = "availableCount_valid"
        if use_twenty:
            score = "Erdos142Interval90.TwentyScore.weight"
            valid_score = "Erdos142Interval90.TwentyScore.valid"
        visited=0
        def visit(state):
            nonlocal visited
            visited+=1
            n,prior,banned,need,candidates=state
            if candidates==0:
                return 1,None
            assert need>0
            available=((1<<n)-1) & ~banned
            room=(sum(small[(available>>j)&4095] for j in range(0,n,12)) if right==14 else available.bit_count())
            if use_twenty:
                room = score_twenty(n,available,cap20)
            if room<need:
                return 1,None
            j=n-1
            children=[(j,prior,banned,need,candidates)]
            if not ((banned>>j)&1):
                active=prior | (1<<j)
                blocked=banned
                for req,excluded in reverse[j]:
                    if active & req == req:
                        blocked |= excluded
                choices=candidates
                for req,bad in crossing[j]:
                    if active & req == req:
                        choices &= ~bad
                children.append((j,active,blocked,need-1,choices))
            total=1
            sub=[]
            for child in children:
                nodes,trace=visit(child)
                total+=nodes
                sub.append((child,trace))
            return total,sub if total>256 else None
        initial=(45,seed,initial_bans,target,universe)
        nodes,trace=visit(initial)
        if use_twenty:
            expected = json.loads((HERE/"matrix/fixed-right-class1461-twenty.json").read_bytes())
            assert fixed_rows == expected["fixed_rows"] and len(roots) == expected["root_units"]
            assert initial_bans == expected["initial_banned"]
        else:
            expected = example["report"]
        assert nodes == visited == expected["nodes"]
        leaves=[]
        joins=[]
        def prop(state):
            n,p,b,k,c=state
            return f"possible {score} rev enc cross {n} {p} {b} {k} {hex(c)} = false"
        def emit(state,children):
            if children is None:
                label=f"ground{len(leaves)}"
                leaves.append(f"theorem {label} : {prop(state)} := by decide +kernel")
                return label
            tags=[emit(child,sub) for child,sub in children]
            n,p,b,k,c=state
            args=(f"(score := {score}) (internal := rev) (e := enc) (rows := cross) "
                  f"(n := {n-1}) (prior := {p}) (banned := {b}) (k := {k-1}) (candidates := {hex(c)})")
            term=(f"no_blocked {args} (by decide +kernel) {tags[0]}" if len(tags)==1
                  else f"no_split {args} {tags[0]} {tags[1]}")
            label=f"join{len(joins)}"
            joins.append(f"private theorem {label} : {prop(state)} := {term}")
            return label
        final=emit(initial,trace)
        def ground(i):
            return kernel(stem+"Ground"+str(i//16),[base],space,leaves[i:i+16])
        with ThreadPoolExecutor(max_workers=2) as pool:
            pieces=list(pool.map(ground,range(0,len(leaves),16)))
        if right==14:
            endpoint=[
                "theorem upper {s : Nat → Bool} (free : Free s 90) (extreme : count s 45 23 = 14) : count s 0 45 ≤ 18 := by",
                "  have member := prefix_membership free extreme originalWords completeTail",
                "  have covered := enc.of_verified originalWords 0 verified member",
                f"  have result := upper_of_prefix free {score} Erdos142Interval90.TwelveScore.valid rev enc cross covered 19 {final}",
                "  omega", "",
                "theorem whole {s : Nat → Bool} (free : Free s 90) (extreme : count s 45 23 = 14)",
                "    (right : count s 45 45 ≤ 22) : count s 0 90 ≤ 40 := by",
                "  have left := upper free extreme",
                "  have size : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45",
                "  omega"]
        else:
            if use_twenty:
                bound_lines = ["  have present := of_decide_eq_true (List.all_eq_true.mp shared _ member)",
                    f"  have left := upper_of_fixed free {score} {valid_score} rev initialRules enc cross represented "
                    f"{fixed} {target} (by decide +kernel) present {final}"]
            else:
                bound_lines = [f"  have left := upper_of_matrix free {score} {valid_score} rev enc cross represented {target} {final}"]
            endpoint=[
            "theorem upper {s : Nat → Bool} (free : Free s 90) (member : mask s 45 45 ∈ originalWords) : count s 0 90 ≤ 40 := by",
            "  have represented := Encoding.represents (enc.of_verified originalWords 0 verified member)",
            *bound_lines,
            "  have size := of_decide_eq_true (List.all_eq_true.mp populations _ member)",
            "  rw [← right_population s] at size",
            "  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45",
            "  omega"]
        end=kernel(stem+"Complete",pieces,space,joins+endpoint)
        ax=stock.audit(build,stem+"Audit",[(end,space+".upper"),("ImplicitMatrix","Erdos142Interval90.CrossingMatrix.upper_of_matrix")]+([(end,space+".whole")] if right==14 else []))
        result=dict(right=right,count=size,states=nodes,ground=len(leaves),branches=len(joins),axioms=ax,
                    first=words[0],last=words[-1],source=os.environ["GITHUB_SHA"],compiler=version,exit_status=0)
        if use_twenty:
            result.update(central_width=12, central_prefix=class_key, capacity_width=20)
        results.append(result)
        (build/(stem+"-receipt.json")).write_text(json.dumps(result,indent=2)+"\n")
        print(json.dumps(result),flush=True)


if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]),int(sys.argv[4]),
        int(sys.argv[5]) if len(sys.argv)>5 else None)
