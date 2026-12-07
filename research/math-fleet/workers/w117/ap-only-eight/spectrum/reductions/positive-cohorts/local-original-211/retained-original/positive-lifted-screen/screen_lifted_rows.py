"""Screen every checked original-LRAT addition on all original bare-BCP guards simultaneously."""
import argparse
import collections
import gzip
import hashlib
import json
from pathlib import Path

EXPECTED = {
    "2122": ("d4c2904df349e89dc8c3d4be0538149d2771910f83225146ff59ffcebfc208e5",281480),
    "179": ("aae4fd1b673c34b432934318140f391ee9e775a92dcaf51cb0225c09b82a994f",83703),
}
def indices(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def run():
    p=argparse.ArgumentParser()
    p.add_argument("boards",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("proofs",type=Path,nargs="+")
    a=p.parse_args()
    boards=json.loads(a.boards.read_text())
    false_at=[int(x,16) for x in boards["false_at"]]
    feasible=int(boards["original_feasible"],16)
    assert feasible.bit_count()==1706 and len(false_at)==557
    for x in range(1,279): assert not false_at[278+x] & false_at[278-x]
    prior=set(boards["known"])
    result={"original_sha256":boards["original_sha256"],"canonical_roster_sha256":boards["roster_sha256"],
            "known_pin":boards["known_pin"],"bare_conflicts":2191-feasible.bit_count(),"first_round":True,"families":[]}
    for path in a.proofs:
        label=path.name.split("-")[0]
        expect_sha, expect_n=EXPECTED[label]
        digest=hashlib.sha256()
        widths=collections.Counter()
        conflicts={}
        units={}
        fired=[]
        learned=0
        with gzip.open(path,"rb") as body:
            for line in body:
                digest.update(line)
                clause_end=line.index(b" 0 ")
                fields=list(map(int,line[:clause_end].split()))
                label_id=fields[0]
                if len(fields)<2: raise ValueError(("unexpected unconditional empty",label_id))
                if label_id!=21602+learned+1: raise ValueError(("unexpected proof addition",label_id,learned))
                row=fields[1:]
                learned+=1
                widths[len(row)]+=1
                all_false=feasible
                one=0
                for lit in row:
                    f=false_at[278+lit]
                    one=(one & f) | (all_false & ~f)
                    all_false &= f
                    if not (one|all_false): break
                if not (one|all_false): continue
                for lit in row:
                    one &= ~false_at[278-lit]
                if not (one|all_false): continue
                changed_units={}
                for lit in row:
                    forced=one & ~false_at[278+lit]
                    if forced:
                        ids=list(indices(forced))
                        changed_units[str(lit)]=ids
                        for case in ids: units.setdefault((case,lit),label_id)
                for case in indices(all_false): conflicts.setdefault(case,label_id)
                fired.append({"id":label_id,"row":row,"conflicts":list(indices(all_false)),"forced":changed_units})
        assert learned==expect_n and digest.hexdigest()==expect_sha,(learned,digest.hexdigest())
        table={"proof":label,"positive_lrat_sha256":digest.hexdigest(),"learned":learned,"widths":dict(sorted(widths.items())),
                "directly_firing_rows":len(fired),"bare_feasible_new_conflicts":dict(sorted(conflicts.items())),
                "previously_uncovered_conflict_ids":sorted(set(conflicts)-prior),
                "new_literals":len(units),"guards_with_new_literals":len({case for case,lit in units}),
                "previously_uncovered_new_literals":[[case,lit,reason] for (case,lit),reason in sorted(units.items()) if case not in prior],
                "earliest_new_unit_reasons":[[case,lit,reason] for (case,lit),reason in sorted(units.items())]}
        result["families"].append(table)
        with (a.out/(label+"-firing.jsonl.gz")).open("wb") as out:
            with gzip.GzipFile(fileobj=out,mode="wb",mtime=0) as gz:
                for row in fired: gz.write((json.dumps(row,separators=(",",":"))+"\n").encode())
        print(label,learned,"first conflicts",len(conflicts),"previously open",table["previously_uncovered_conflict_ids"],
              "all units",len(units),"new at previously open",len(table["previously_uncovered_new_literals"]),flush=True)
    (a.out/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__": run()
