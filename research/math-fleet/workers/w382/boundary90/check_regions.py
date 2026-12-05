"""Check both boundary classes of a sharp 90-site example, covering every dense first half in each class."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE=Path(__file__).resolve().parent
WORK=HERE.parent
sys.path.insert(0,str(WORK/"wide"))
from generate import CAP,Domain,NS,base,header,END
sys.path.insert(0,str(WORK/"extrema"))
from check import COMPILER,PIN,audit,kernel

# The two classes come from opposite ends of the same 40-point witness.
SEEDS={"A":(20,377783,161,17239), "B":(24,12957879,176,1858)}
LANES=16

def write(path,value):
    path.write_text(json.dumps(value,indent=2)+"\n")

def read(path):
    return json.loads(path.read_bytes())

def enumerate_region(depth,code):
    assert code<1<<depth
    assert all(not (code & code>>d & code>>(2*d) & code>>(3*d)) for d in range(1,(depth-1)//3+1))
    hits=[]; nodes=0
    def visit(i,m,needed):
        nonlocal nodes
        nodes+=1
        if needed>CAP[45-i]:return
        if i==45:
            hits.append(m)
            return
        visit(i+1,m,needed)
        if all(not all(m>>j&1 for j in (i-d,i-2*d,i-3*d)) for d in range(1,i//3+1)):
            visit(i+1,m|(1<<i),max(0,needed-1))
    visit(depth,code,max(0,21-code.bit_count()))
    return sorted(hits),nodes

def restore_cases(label,folder):
    sys.path.insert(0,str(WORK/"affine"))
    from suffix_anchors import footprint,valid
    folder.mkdir(parents=True,exist_ok=True)
    depth,prefix,expected,visits=SEEDS[label]
    words,nodes=enumerate_region(depth,prefix)
    assert (len(words),nodes)==(expected,visits)
    proof=read(HERE/"rational-receipt.json")[label]
    parts=[]
    for item in proof["chunks"]:
        data=(HERE/item["path"]).read_bytes()
        assert len(data)==item["bytes"] and hashlib.sha256(data).hexdigest()==item["sha256"]
        parts.append(data)
    data=b"".join(parts)
    assert len(data)==proof["gzip_bytes"] and hashlib.sha256(data).hexdigest()==proof["gzip_sha256"]
    unpacked=gzip.decompress(data)
    assert hashlib.sha256(unpacked).hexdigest()==proof["raw_sha256"]
    leaves=0;counts=Counter()
    for expected_mask,line in zip(words,unpacked.splitlines(),strict=True):
        mask,tree=json.loads(line)
        assert mask==expected_mask
        tests=footprint(tree,40-mask.bit_count())
        assert valid(mask,tests)
        leaves+=len(tests);counts[mask.bit_count()]+=1
    assert leaves==proof["leaves"] and {str(k):v for k,v in counts.items()}==proof["populations"]
    (folder/"physical45.jsonl.gz").write_bytes(data)
    write(folder/"width-90.json",dict(upper=40,width=90,depth=depth,prefix=prefix,populations=counts,
          search_nodes=nodes,physical_sha256=proof["gzip_sha256"],verified=dict(profiles=len(words),leaves=leaves)))

class Region(Domain):
    def __init__(self,label,folder):
        super().__init__(45,folder)
        self.label=label
        d,m,expected,visits=SEEDS[label]
        self.start=(d,m,max(0,21-m.bit_count()))
        assert len(self.words)==expected and all(w%2**d==m for w in self.words)

    def stem(self,i):
        return f"R90{self.label}Group{i:03}"

    def front(self):
        leaves=[]
        def descend(p,words):
            off,on=self.children(p)
            if not off or len(words)<=6:
                leaves.append((p,words));return
            bit=1<<p[0]
            descend(off,[w for w in words if not w&bit])
            yes=[w for w in words if w&bit]
            if on:descend(on,yes)
            else:assert not yes
        descend(self.start,list(self.words))
        return leaves

    def finish(self,build,plan):
        ids={tuple(p):j for j,p in enumerate(plan["roots"])}
        names=["PrefixRegion"]+[self.stem(j) for j in range(len(ids))]
        joins=[]
        def visit(p):
            if p in ids:return self.stem(ids[p])+"_safe"
            a,b=self.children(p);off=visit(a)
            on="Or.inr "+visit(b) if b else "Or.inl (by decide +kernel)"
            label=f"regionJoin{len(joins)}"
            joins.append(f"private theorem {label} : Safe 45 {self.args(p)} :=\n  step (by decide) {off} ({on})")
            return label
        root=visit(self.start)
        d,m,need=self.start
        name="R90"+self.label+"Complete"
        src=header(names)+"namespace "+name+"\n"+"\n\n".join(joins)
        src+=f"\ntheorem bound : Erdos142Interval90.PrefixRegion.PrefixBound {d} {m} :=\n  Erdos142Interval90.PrefixRegion.from_safe (size := {m.bit_count()}) (by decide) (by decide +kernel) (by decide) (by decide +kernel) {root}\n"
        src+="#print axioms bound\nend "+name+"\n"+END
        (build/(name+".lean")).write_text(src)
        kernel(build,name)
        return name

def compile_base(build,prior):
    assert read(build/"plan.json")["worker"]=="fc105956bbf4a0a863ba88fad6ab32f2a39f6081"
    for name,digest in (("EndpointReduction","8b4a9f53d32faa50ff881fcb58d35bc3b971a08d"),
                        ("IntervalMonotone","0b9c300690d11d293cd8675eb836c66df7515be0")):
        raw=(prior/(name+".lean")).read_bytes()
        assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==digest
        (build/(name+".lean")).write_bytes(raw);kernel(build,name)
    for folder,name in (("lean","Parity"),("lean","Orientation"),("span","Dense33Base")):
        shutil.copyfile(WORK/folder/(name+".lean"),build/(name+".lean"));kernel(build,name)
    base(build,40);kernel(build,"WideBase")
    shutil.copyfile(HERE/"PrefixRegion.lean",build/"PrefixRegion.lean");kernel(build,"PrefixRegion")
    verdict=audit(build,"AuditPrefixRegion",[("PrefixRegion","Erdos142Interval90.PrefixRegion."+name) for name in ("from_safe","two_ends")])
    from verify_unit import audit as audit_integer
    audit_integer(enumerate_region)
    plans={}
    for label in SEEDS:
        folder=build/("cases"+label)
        restore_cases(label,folder)
        domain=Region(label,folder)
        plans[label]=domain.plan(LANES)
        assert plans[label]["profiles"]==len(domain.words)
    write(build/"regions-plan.json",dict(worker=os.environ["GITHUB_SHA"],groups=plans,base_axioms=verdict))

def lane(build,plan,j):
    names=[];decls=[];group_ids={}
    for label,spec in plan["groups"].items():
        domain=Region(label,build/("cases"+label));front=domain.front()
        assert [list(p) for p,words in front]==spec["roots"]
        assigned=spec["bins"][j];group_ids[label]=assigned
        for i in assigned:
            p,words=front[i]
            modules=domain.classifier(i,p,words,build)
            for nm in modules:kernel(build,nm)
            names.extend(modules);decls.append((modules[-1],NS+"."+modules[-1]+"_safe"))
    audit_name=f"AuditRegionLane{j:02}"
    verdict=audit(build,audit_name,decls)
    receipt=f"region-lane{j:02}.json"
    write(build/receipt,dict(worker=plan["worker"],lane=j,groups=group_ids,axioms=verdict,exit_status=0))
    with tarfile.open(f"regions-lane-{j:02}.tar.gz","w:gz",compresslevel=2) as tar:
        for name in names:
            for ext in (".lean",".olean",".command",".log"):
                leaf=name+ext;tar.add(build/leaf,arcname=leaf)
        for leaf in (receipt,audit_name+".lean",audit_name+".jsonl",audit_name+".command"):
            tar.add(build/leaf,arcname=leaf)

def join(build,plan,version):
    for j in range(LANES):
        item=read(build/f"region-lane{j:02}.json")
        assert item["worker"]==plan["worker"] and j==item["lane"]
        assert item["groups"]=={k:s["bins"][j] for k,s in plan["groups"].items()}
    results=[]
    for label,spec in plan["groups"].items():
        jobs=[i for lane in spec["bins"] for i in lane]
        assert sorted(jobs)==list(range(len(spec["roots"])))
        domain=Region(label,build/("cases"+label))
        results.append(domain.finish(build,spec))
    module="R90Boundary"
    shutil.copyfile(HERE/(module+".lean"),build/(module+".lean"))
    kernel(build,module)
    names=[(nm,NS+"."+nm+".bound") for nm in results]
    names.extend((module,"Erdos142Interval90.PrefixRegion."+nm) for nm in ("boundary_upper","boundary_sharp"))
    checked=audit(build,"AuditR90Boundary",names)
    reports={k:read(build/("cases"+k)/"width-90.json") for k in SEEDS}
    write(build/"regions-receipt.json",dict(worker=plan["worker"],compiler=version,axioms=checked,
         cases=reports,exit_status=0))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=("prepare","lane","join"));p.add_argument("build",type=Path)
    p.add_argument("--prior",type=Path);p.add_argument("--index",type=int)
    a=p.parse_args();build=a.build.resolve()
    version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
    assert COMPILER in version
    if a.mode=="prepare":compile_base(build,a.prior)
    else:
        plan=read(build/"regions-plan.json")
        assert plan["worker"]==os.environ["GITHUB_SHA"]
        if a.mode=="lane":lane(build,plan,a.index)
        else:join(build,plan,version)
