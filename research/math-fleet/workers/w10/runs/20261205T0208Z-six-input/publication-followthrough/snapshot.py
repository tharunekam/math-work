"""Replay an offline comparison of pinned Git trees and team ledger snapshots."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import subprocess
import sys

directory = Path(__file__).resolve().parent
coord = directory.parent.parent
sys.path.insert(0, str(coord / 'future-host-preflight'))
import agent_claims

MAIN = 'b0bbcac4242c16bde5fa7f9d530eedf5fd5f2c5a'
BASE = 'ad998dbc474cac63701ddb9cdae9335b68af5207'
registry = directory.parent / 'heartbeat-fd2e3aad-034007'
def read(p):
    return json.loads(p.read_bytes())
def git(*args):
    return subprocess.check_output(['git', '--git-dir='+str(directory/'canonical.git'), *args], text=True).strip()
def paths(keys):
    lines = git('ls-tree','-r',MAIN,'--',*sorted(keys)).splitlines()
    return {r.split('\t')[1]: r.split()[2] for r in lines}
prior = read(coord/'publication-phase1'/'candidates.json')['rows']
own = read(coord/'publication-phase1'/'old-open-inventory.json')
intake = read(directory/'queue-input.json')
ready = intake['ready']['files']
state = read(registry/'new')
legacy = read(registry/'l')
queue = agent_claims.older_work(state, 'lefttosolve', legacy['targets'], agent_claims.utc('2026-12-05T03:41:00Z'))
evidence = read(directory/'primary-observations.json')
offers = {r['number']:r['files'][0]['sha'] for r in evidence['other_exact_historical_pull_files']}
current = paths(set(prior) | {r['path'] for r in ready + own} | {'proofs/mo-455291.lean','statements/mo-455291.lean'})
def compare(r):
    new = current.get(r['path'])
    return {'path':r['path'], 'previous':r.get('canonical_blob'), 'current':new, 'offered':r.get('blob') or offers.get(r.get('number')), 'pr':r.get('number')}
historical = [compare(r) for r in own if r.get('canonical_blob') != current.get(r['path'])]
changed = [compare(r) for r in prior.values() if r.get('canonical_blob') != current.get(r['path'])]
ready_rows = [{'path':r['path'], 'kind':r['kind'], 'offered':r['blob'], 'current':current.get(r['path']), 'receipt_sha256':r['receipt_sha256']} for r in ready]
matched = Counter((r['kind'], 'absent' if not r['current'] else 'exact' if r['current']==r['offered'] else 'other') for r in ready_rows)
report = {
    'as_of':'2026-12-05T03:41:00Z','canonical':MAIN,'base':BASE,'tree':git('rev-parse',MAIN+'^{tree}'),
    'changed_source_paths':git('diff','--name-status',BASE,MAIN,'--','proofs','reductions','statements').splitlines(),
    'tip_credit':git('show','-s','--format=%an%n%s',MAIN).splitlines(),
    'user_open_pulls':len(intake['openPRs']), 'current_math_work':intake['mathWork'],
    'older_own_pr_paths_checked':len(own),'older_own_changes':historical,
    'older_ledger_paths_checked':len(prior),'older_ledger_changes':changed,
    'ready_comparison_counts':{k+' / '+v:n for (k,v),n in sorted(matched.items())},'ready':ready_rows,
    'root_dispositions':{
        'Erdos1070.erdos_1070.parts.ii':'Registered part. Earlier foreign PR14157 open.',
        'mo-238755':'Foreign open PR186865 includes the proof in an older batch.',
        'mo-353150':'Foreign open PR186579, plus signed earlier filings.',
        'oeis-a202941':'Open PR107322, reconciled by legacy publisher.',
        'oeis-a203278':'Open PR106341, reconciled by legacy publisher.',
        'mo-20135':'Open foreign PR164315.',
        'mo-485909':'Exact canonical source already recorded complete at 06f74194e709bd3407bebcecba983a00e0e6c779.',
        'mo-489584':'Own fourth full-proof PR193210 already pending.',
        'mo-259626':'Earlier foreign exact full-proof PR193436 remains open.',
        'mo-455291':'Officially checked code previously offered once to pending statement PR182447. Both statement and proof absent on pinned main.',
        'oeis-a354457':state['tasks']['lefttosolve:oeis-a354457'],
        'oeis-a261176.R1.H2.R1.H2':'Signed companion proof still absent; original two-file submission ddd55d9a8ff2a32943ddf1eb. Covered by existing publisher.',
    },
    'planner':{'registry_revision':state['revision'],'snapshot':registry.name,'eligible_work_or_ready_count':len(queue),'owned_true':sum(bool(r['owned']) for r in queue),'note':'The planner lease predicate alone cannot establish absence of other ongoing sessions. See worker statements in primary-observations.json.'},
    'second_root':{'cleared':None,'conditional':'mo-460505','earlier_audit':'../selection-audit/selection.json','additional_checks':{'oeis-a214294':'W70 generation4, two fresh compiler runs, continued integration explicitly assigned.','Erdos1191.erdos_1191.parts.i':'W69 marked in progress at 03:16:40Z, exact proof unresolved. The automation limit is not a handback.','oeis-a154404':'W39 in progress with a recovery automation at last checkpoint.','mo-361229':'W29 in progress with incomplete root and pending component assembly.','arxiv-2609.07551':'W08 handback reported a prior J. D. Jones proof, archive 8a5da92f382799d5256f7f1036cfb8aa755db6fb, desk note1096677. No novelty claim.'},'site':'https://lefttosolve.com/live, public snapshot time 03:09 UTC; https://lefttosolve.com/graveyard. The published active count covers check-ins within fifteen minutes and is not a complete ownership ledger.'},
    'limitations':['This is an exact comparison of pinned paths and named source records, not an all-author batch-PR census.','Own indexed change-request, failed-status and updated/merged searches do not record every individual check.','Green14 PR193849 is open with no comments or dedicated review comments. Its body identifies the nine-file offer. The individual-files API call returned an internal error, so no claim about all nine new exact blob identities is made.','No upstream write, request to maintainers, claim or proof search.']
}
(directory/'report.json').write_text(json.dumps(report,indent=2)+'\n')
