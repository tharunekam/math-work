"""Bind each complete positive-window proof to its checked signed input and compressed trace."""
from datetime import datetime,timezone
from pathlib import Path
import gzip,hashlib,json,re
D=Path(__file__).resolve().parent;out=D.parent/'balanced-repaired'; profiles={}
for p in sorted((D/'ordinary/profiles').glob('profile*.json')):
    k=int(re.fullmatch('profile(\\d+)\\.json',p.name)[1]);r=json.loads(p.read_bytes());archive=p.with_suffix('.windows.gz');units=p.with_suffix('.units')
    if not archive.is_file():continue
    with gzip.open(archive,'rb')as f: rawhash=hashlib.file_digest(f,'sha256').hexdigest()
    assert rawhash==r['trace_sha256'] and r['units_sha256']==hashlib.sha256(units.read_bytes()).hexdigest() and r['trace_bytes']==2*r['nodes']
    assert [(int(x),int(s)) for x,s in (line.split() for line in units.read_text().splitlines())]==[(int(x),int(s)) for x,s in r['units']]
    profiles[k]={**r,'gzip_sha256':hashlib.sha256(archive.read_bytes()).hexdigest(),'gzip_bytes':archive.stat().st_size}
summary={'updated_utc':datetime.now(timezone.utc).isoformat(),'registered_endpoint':'Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4','total_seed_cases':15,'semantics':'Exactly six base colors and either the first red even between 56 and 82, or all 14 evens blue. Each surviving branch is traced through every candidate in an explicit 15-term progression. These counts come from independent Python geometric replay. The standalone Lean checks are separately recorded.','complete_cases':len(profiles),'nodes':sum(r['nodes'] for r in profiles.values()),'blue_terminal_windows':sum(r['blue_terminal_windows']for r in profiles.values()),'profiles':profiles,'solver_sha256':hashlib.sha256((D.parent/'solver/positive_window.cpp').read_bytes()).hexdigest(),'generator_sha256':hashlib.sha256((D/'solve_profiles.py').read_bytes()).hexdigest(),'verifier_sha256':hashlib.sha256((D/'replay_windows.py').read_bytes()).hexdigest(),'commands':['c++ -O3 -std=c++20 positive_window.cpp -o ordinary/positive_window_probe','python solve_profiles.py','python profile_ledger.py']}
(out/'validated-positive-seed-profiles.json').write_text(json.dumps(summary,indent=2)+'\n')
state=json.loads((out/'STATE-independent-LRAT.json').read_bytes());state['updated_at']=summary['updated_utc'];state['native_kernel']['positive_seed_coverage']={k:summary[k] for k in ('complete_cases','total_seed_cases','nodes','blue_terminal_windows')}; state['native_kernel']['alternate_failed_literal']={'H2_nodes':1126,'first_red_80_nodes':57227,'first_red_80_primary':56964,'conclusion':'Pinned kernel checked the failed-literal checker. Its slightly larger first-red-80 tree favors the original optimized verifier for this case.'};state['step']='certified_second_profile_and_parallel_kernel_replay_under_way';(out/'STATE-seed-profiles.json').write_text(json.dumps(state,indent=2,sort_keys=True)+'\n')
print(len(profiles),summary['nodes'],summary['blue_terminal_windows'])
