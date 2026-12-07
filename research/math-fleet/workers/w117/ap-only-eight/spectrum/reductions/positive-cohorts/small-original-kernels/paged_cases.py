"""Generate bounded ordinary-kernel pages for one original signed root, with an explicit LRAT dependency DAG."""
from compile_cases import physical_source, replay, literals
import json
import sys
from pathlib import Path

def generate(case,out,page_size=48):
    original,origins=physical_source()
    base=len(original)
    actions=case["steps"]
    guard=case["guard"]
    db=original.copy()
    for row,hints in actions:
        replay(db,row,hints)
        db.append(row)
    assert actions[-1][0]==[-x for x in guard]
    n=len(actions)
    out.mkdir(parents=True,exist_ok=True)
    def page(i):
        return (i-1)//page_size
    def module(p):
        return f"OrigRUP{case['id']}Page{p:03d}"
    exports={n}
    for i, (_,hs) in enumerate(actions,1):
        exports.update(h-base for h in hs if h>base and page(h-base)!=page(i))
    modules=[]
    for p,start in enumerate(range(1,n+1,page_size)):
        stop=min(n+1,start+page_size)
        ids=range(start,stop)
        allrefs={h for i in ids for h in actions[i-1][1]}
        original_ids=sorted(h for h in allrefs if h<=base)
        prev_ids=sorted(h-base for h in allrefs if base<h<base+start)
        parents=sorted({page(i) for i in prev_ids})
        indices={h:j for j,h in enumerate(original_ids,1)}
        indices.update({base+h:len(original_ids)+j for j,h in enumerate(prev_ids,1)})
        indices.update({base+i:len(original_ids)+len(prev_ids)+j for j,i in enumerate(ids,1)})
        src=["import HistoricalRUPPages"]+[f"import {module(q)}" for q in parents]
        src+=["","set_option maxHeartbeats 0","set_option maxRecDepth 100000","",f"namespace {module(p)}",
              "open Green17Bridge Green17Bridge.RUP W117HistoricalRUP",
              "private def origins : List Origin := ["+",".join(origins[h-1] for h in original_ids)+"]",
              "private def previous : List Clause := ["+",".join(f"{module(page(i))}.row{i}" for i in prev_ids)+"]"]
        def terms(i):
            return "["+",".join(str(indices[h]) for h in actions[i-1][1])+"]"
        for i in ids:
            visibility="" if i in exports else "private "
            src.append(f"{visibility}def row{i} : Clause := "+literals(actions[i-1][0]))
        src+=["private def steps : List Step := [\n  "+",\n  ".join(f"(row{i},{terms(i)})" for i in ids)+"\n]",
              "private theorem valid : origins.all Origin.valid = true := by decide +kernel",
              "private theorem computed : checkAdditions ((origins.map Origin.clause) ++ previous).toArray steps = true := by decide +kernel",
              "private theorem rows (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :",
              "    ∀ s ∈ steps, s.1.eval f = true := by",
              "  apply mixed_consequences f hf origins valid previous _ steps computed",
              "  intro c hc"]
        if not prev_ids:
            src+=["  cases hc"]
        else:
            src+=["  simp only [previous, List.mem_cons, List.not_mem_nil, or_false] at hc"]
            if len(prev_ids)==1:
                src+=["  subst c",f"  exact {module(page(prev_ids[0]))}.good{prev_ids[0]} f hf"]
            else:
                src+=["  rcases hc with "+" | ".join("rfl" for _ in prev_ids)]
                src += [f"  · exact {module(page(i))}.good{i} f hf" for i in prev_ids]
        for i in ids:
            if i not in exports:
                continue
            src+=[f"theorem good{i} (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) : (row{i}).eval f = true := by",
                  f"  apply rows f hf (row{i}, {terms(i)})",
                  "  exact "+"List.mem_cons_of_mem _ ("*(i-start)+"List.mem_cons_self"+")"*(i-start)]
        if n in ids:
            src+=["def guard : Clause := "+literals(guard),
                  "theorem original (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) : Blocked f guard := by",
                  "  apply blocked_of_negGuard",f"  exact good{n} f hf"]
        src.append(f"end {module(p)}")
        exported=[i for i in ids if i in exports]
        assert exported
        src.append(f"#print axioms {module(p)}.good{exported[-1]}")
        if n in ids:
            src.append(f"#print axioms {module(p)}.original")
        (out/(module(p)+".lean")).write_text("\n".join(src)+"\n")
        modules.append(dict(name=module(p),parents=[module(q) for q in parents],steps=len(ids),
                            hints=sum(len(actions[i-1][1]) for i in ids),exports=exported))
    return dict(id=case["id"],guard=guard,pages=modules,final=modules[-1]["name"]+".original")

if __name__=="__main__":
    records=json.loads(Path(sys.argv[1]).read_text())
    case=next(c for c in records if c["id"]==int(sys.argv[2]))
    out=Path(sys.argv[3])
    result=generate(case,out,int(sys.argv[4]) if len(sys.argv)>4 else 48)
    (out/"modules.json").write_text(json.dumps(result,indent=2)+"\n")
