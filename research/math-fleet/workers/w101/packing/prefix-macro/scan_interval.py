"""Classify all square-area oblong inventories in a bounded interval that include its first label."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from scan_counts import survey
from scan_weights import separate, verifies
from survey import solve_boards

def digest(rows):
    return sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()

def classify(first,last,solver,budgets,certificate_path=None):
    from scipy import __version__ as scipy_version
    scan_counts,remaining=survey(first,last,only_min=True)
    certificates=[]
    unresolved=[]
    dual_results=Counter()
    for side,mask in remaining:
        labels=[k for k in range(first,last+1) if mask>>(k-first)&1]
        result=separate(side,labels)
        dual_results[result["status"]]+=1
        if result["status"]=="impossible":
            assert verifies(side,labels,result["weights"])
            certificates.append([side,mask,result["weights"]])
        else:
            unresolved.append([side,mask])
    if certificate_path:
        certificate_path.write_text(json.dumps(certificates,separators=(",",":")))
    stages=[]
    witnesses=[]
    for budget in budgets:
        if not unresolved: break
        boards=[(side,[(k,k+1,k) for k in range(first,last+1) if mask>>(k-first)&1])
                for side,mask in unresolved]
        partial=[]
        visits=0
        for offset in range(0,len(boards),80):
            outcomes=solve_boards(solver,boards[offset:offset+80],budget)
            for index,(status,count,path) in outcomes.items():
                visits+=count
                case=unresolved[offset+index]
                if status<0: partial.append(case)
                if status==1: witnesses.append([*case,path])
        stages.append(dict(budget=budget, tested=len(boards), visits=visits,
                           unresolved=len(partial), remaining_sha256=digest(partial)))
        unresolved=partial
    return dict(interval=[first,last], minimum_required=first, scan_counts=scan_counts,
                linear_solver="scipy "+scipy_version, separation_results=dict(dual_results),
                exact_certificates_sha256=digest(certificates), geometry=stages,
                witnesses=witnesses, unresolved=unresolved)

if __name__ == "__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("first",type=int)
    cli.add_argument("last",type=int)
    cli.add_argument("solver",type=Path)
    cli.add_argument("--budgets",nargs="+",type=int,default=[75000,500000,3500000,25000000])
    cli.add_argument("--certificates",type=Path)
    args=cli.parse_args()
    if not 1<=args.first<=args.last or any(n<=0 for n in args.budgets):
        cli.error("Expected positive ordered labels and node limits")
    print(json.dumps(classify(args.first,args.last,str(args.solver.resolve()),args.budgets,
                              args.certificates),indent=2))
