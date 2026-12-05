"""Check a 1,017-clause compressed bundle and infer the branch reasons in Lean."""
import argparse,json,re,subprocess,time
from hashlib import sha256
from pathlib import Path
HERE=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('lean',type=Path);a=p.parse_args()
    w=a.work.resolve();file=HERE/'Unguided.lean'
    group=re.search(r'(?m)^private def group6 : List Nat := (.+)$',(w/'Bundle128.lean').read_text()).group(1)
    gap=(HERE.parent/'clustered/GroupDecoder.lean.in').read_text().split('private def gaps',1)[1].split('@@GROUPS@@',1)[0]
    s='import InferProgram\nnamespace W40Unguided\nopen W40Rules W40PairData W40Reflection W40Coloring W40ProgramSearch\nprivate def gaps'+gap
    s+='\nprivate def pages : List Nat := '+group+'\ndef ids := pages.flatMap unpack\n'
    s+='def tree : W40ProgramSearch.Plan := .split (color 9 10 11, true) .leaf .leaf\n'
    # The original DIMACS number for the single branch is 526.
    from itertools import combinations
    tri=list(combinations(range(16),3))[525];s=s.replace('color 9 10 11','color '+' '.join(map(str,tri)))
    s+='set_option maxRecDepth 65536 in\nset_option maxHeartbeats 10000000 in\ntheorem verified : accepts (cube 26) (cube 263) ids tree = true := by decide +kernel\n'
    s+='theorem pair26_263 {h : Coloring} (hl : Holds h (cube 26)) (hr : Holds (mirror h) (cube 263)) : Target h := W40ProgramSearch.target verified hl hr\nend W40Unguided\n#print axioms W40Unguided.verified\n#print axioms W40Unguided.pair26_263\n'
    file.write_text(s); local=w/file.name;local.write_text(s)
    ck=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o','Unguided.olean',local.name]
    t=time.monotonic();q=subprocess.run(ck,cwd=w,capture_output=True,text=True)
    rec=dict(groups=128,selected_group=6,clause_count=1017,representative_pair=['n00026','n00263'],splits=1,terminal_conflicts=2,
             supplied_propagation_reasons=0,command=ck,version=subprocess.check_output([a.lean.resolve(),'--version'],text=True).strip(),
             stdout=q.stdout,stderr=q.stderr,exit=q.returncode,seconds=round(time.monotonic()-t,3),source_sha256=sha256(file.read_bytes()).hexdigest(),
             search_source_sha256=sha256((HERE/'InferProgram.lean').read_bytes()).hexdigest())
    if not q.returncode:rec['olean_sha256']=sha256((w/'Unguided.olean').read_bytes()).hexdigest()
    (HERE/'unguided-receipt.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True);raise SystemExit(q.returncode)
if __name__=='__main__':main()
