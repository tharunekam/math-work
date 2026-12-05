"""Recompute exact signed guards from all archived, kernel-accepted component sources."""
import hashlib, json, re
from pathlib import Path
root=Path(__file__).resolve().parent
residual=root.parents[1]
hist=residual/"frontier/historical-cover"
text=(hist/"HistoricalCover.lean").read_text()
trees={}
for name,term in re.findall(r"(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)",text):
    tokens=re.findall(r"\(|\)|\.split|\.leaf|part\d+|\d+",term)
    assert "".join(tokens)=="".join(term.split())
    it=iter(tokens)
    def parse():
        x=next(it)
        if x==".leaf": return None
        if x in trees: return trees[x]
        assert x=="(" and next(it)==".split"
        v=int(next(it))+1
        yes,no=parse(),parse()
        assert next(it)==")"
        return v,yes,no
    trees[name]=parse()
    assert next(it,None) is None
guards=[]
def walk(t,g):
    if t is None: guards.append(g); return
    v,l,r=t
    walk(l,g+(v,))
    walk(r,g+(-v,))
walk(trees["historicalTree"],())
assert len(guards)==len(set(guards))==2191
idx={g:i for i,g in enumerate(guards)}
assert len(idx)==2191
def receipt(src):
    record=src.with_suffix(".receipt").read_text()
    assert "exit_status=0" in record and "Lean (version 4.33.1" in record
    assert hashlib.sha256(src.read_bytes()).hexdigest()+"  "+src.name in record
    for line in record.splitlines():
        if "depends on axioms:" in line:
            assert set(re.search(r"\[(.*?)\]",line)[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
    assert "axioms" in record
def ids(src):
    receipt(src)
    entries=re.findall(r"⟨\[(.*?)\],",src.read_text())
    out=[]
    for guard in entries:
        literals=re.findall(r"\((\d+), (true|false)\)",guard)
        assert literals
        vals=tuple((int(v)+1)*(1 if sign=="true" else -1) for v,sign in reversed(literals))
        assert vals in idx
        out.append(idx[vals])
    assert out
    return out
def module(directory,assembly,pattern):
    receipt(directory/(assembly+".lean"))
    return [i for src in sorted(directory.glob(pattern)) for i in ids(src)]
groups={
 "HistoricalRemaining":module(hist/"kernel","HistoricalRemaining","HistoricalPart[0-9][0-9].lean"),
 "LookaheadAssembly":module(residual/"verification/lookahead-kernels","LookaheadAssembly","LookaheadPart[0-9][0-9].lean"),
 "MultiChoiceAssembly":module(residual/"verification/multichoice-kernels","MultiChoiceAssembly","MultiChoicePart[0-9][0-9].lean"),
 "TwoLevelAssembly":module(residual/"verification/twolevel-kernels","TwoLevelAssembly","TwoLevelPart[0-9][0-9].lean"),
}
for n in range(3):
    name=f"HistoricalMulti{n:02d}"
    groups[name]=ids(hist/"kernel"/(name+".lean"))
a=json.loads((root/"accepted-union-v2.json").read_text())
assert all(sorted(v)==sorted(a["per_module_ids"][k]) for k,v in groups.items())
covered=set(i for v in groups.values() for i in v)
assert len(covered)==529
assert sorted(covered)==a["distinct_certified_terminal_ids"]
assert sorted(set(range(2191))-covered)==a["uncovered_by_these_modules"]
counter=0
def prune(t):
    global counter
    if t is None:
        yes=counter in covered
        counter+=1
        return yes,int(yes)
    l,lp=prune(t[1]); r,rp=prune(t[2])
    return (True,1) if l and r else (False,lp+rp)
_,count=prune(trees["historicalTree"])
assert count==a["maximal_closed_prefix_count"]
print(json.dumps({"source_bound_distinct":len(covered),"remaining":2191-len(covered),"maximal_closed_prefixes":count,"whole_H4_proved":False}))
