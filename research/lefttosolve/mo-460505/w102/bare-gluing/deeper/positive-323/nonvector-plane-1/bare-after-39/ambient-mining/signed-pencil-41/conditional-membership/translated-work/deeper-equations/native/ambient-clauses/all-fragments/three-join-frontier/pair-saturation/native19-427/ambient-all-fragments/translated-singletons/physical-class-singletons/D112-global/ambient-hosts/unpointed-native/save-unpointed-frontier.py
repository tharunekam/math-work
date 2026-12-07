"""Consolidate finished exact jobs and produce a prefix-free W102 recovery frontier."""
import argparse
import hashlib
import json
from pathlib import Path


PARENT=(0,0,0)
CATALOGUE="fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"


def within(prefix,child):
    return len(child)>=len(prefix) and child[:len(prefix)]==prefix


def one_task(path,lines):
    if not within(PARENT,path) or len(path)<=len(PARENT):
        raise ValueError("task outside reservation")
    results=[line.split() for line in lines if line.startswith("status ")]
    if len(results)!=1 or results[0][1] not in ("closed","budget","witness"):
        raise ValueError("an absent or unknown result cannot be used as a certificate")
    status=results[0][1]
    frontier=[tuple(map(int,line.split()[1:])) for line in lines if line.startswith("pending ")]
    if bool(frontier)!=(status=="budget"):
        raise ValueError("inconsistent remainder")
    if any(not within(path,entry) for entry in frontier):
        raise ValueError("subtree outside the checked prefix")
    chosen=[tuple(map(int,line.split()[1:])) for line in lines if line.startswith("mark ")]
    return {"prefix":path,"status":status,"nodes":int(results[0][3]),"dead":int(results[0][5]),
            "pending":frontier,"witness":chosen}


def completed(path):
    current=None;lines=[]
    for line in path.read_text().splitlines():
        if line.startswith("task "):
            if current is not None:
                raise ValueError("unterminated record before another task")
            current=tuple(map(int,line.split()[1:]));lines=[]
        elif line=="end_task":
            if current is None:raise ValueError("orphaned task terminator")
            yield one_task(current,lines);current=None
        elif current is not None:lines.append(line)
    # A still-writing or interrupted final record is not considered complete.


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--input",type=Path,required=True)
    p.add_argument("--first-zero",type=Path,required=True)
    p.add_argument("--first-one",type=Path,required=True)
    p.add_argument("--log",type=Path,action="append",default=[])
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--worklist",type=Path)
    a=p.parse_args()
    if hashlib.sha256(a.input.read_bytes()).hexdigest()!=CATALOGUE:raise ValueError("wrong catalogue")
    pending={PARENT+(i,) for i in range(86)}
    initial=[one_task(PARENT+(i,),f.read_text().splitlines()) for i,f in enumerate((a.first_zero,a.first_one))]
    instances=initial+[item for path in a.log for item in completed(path)]
    positive=[]
    for item in instances:
        key=item["prefix"]
        if key not in pending:raise ValueError("repeated or overlapping task")
        pending.remove(key)
        if len(set(item["pending"]))!=len(item["pending"]):raise ValueError("duplicate residual")
        pending.update(item["pending"])
        if item["status"]=="witness":positive.append(item)
    if any(row[:k] in pending for row in pending for k in range(len(row))):
        raise ValueError("overlapping residual prefixes")
    result={"input_sha256":CATALOGUE,"search_source":"5a2c92bda290f7a265b5da527b15a949cfb9ca7b",
      "condition":"sample 323, D112=1637; frozen original marked choices 15763/808 and 51691/106",
      "parent_prefix":PARENT,"parent_choices":86,"finished_tasks":len(instances),
      "nodes":sum(row["nodes"] for row in instances),"dead_leaves":sum(row["dead"] for row in instances),
      "closed_immediate_choices":[i for i in range(86) if not any(within(PARENT+(i,),p) for p in pending)
                                  and not any(within(PARENT+(i,),r["prefix"]) for r in positive)],
      "positive":positive,"complete":not pending,"remaining_prefixes":sorted(pending),
      "completed_runs":[{k:v for k,v in row.items() if k not in ("pending","witness")} for row in instances]}
    a.out.write_text(json.dumps(result,separators=(",",":"),sort_keys=True)+"\n")
    if a.worklist:
        a.worklist.write_text("".join(" ".join(map(str,k))+"\n" for k in sorted(pending)))


if __name__=="__main__":main()
