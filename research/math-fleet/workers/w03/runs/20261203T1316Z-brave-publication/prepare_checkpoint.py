import datetime
import hashlib
import json
import pathlib
import subprocess

root = pathlib.Path(__file__).resolve().parent
repo = root.parents[2] / 'fleet-math-work'
branch = 'origin/research/math-fleet/w03'
worker_path = 'research/math-fleet/workers/w03'
run_path = worker_path + '/runs/20261203T1316Z-brave-publication'
run_id = 'codex-w03-5e79e4361529-20261203T1316Z-brave-publication'
now = datetime.datetime.now(datetime.timezone.utc).isoformat()

def git(*args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

parent = git('rev-parse', branch).decode().strip()
tree = git('rev-parse', parent + '^{tree}').decode().strip()
assert parent == 'b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6'
state = json.loads(git('show', parent + ':' + worker_path + '/STATE.json'))
fence = json.loads((root / 'control-take-proposal/readback.json').read_text())
lease = fence['worker']['lease']
assert lease['run_id'] == run_id and lease['target'] == 'mo-474969'
assert lease['worker_generation'] == 6 and fence['target']['generation'] == 2

for old in ('latest_graph_proof', 'latest_covering_proof'):
    if isinstance(state.get(old, {}).get('public_desk'), dict):
        state[old]['public_desk'].pop('lease', None)
if isinstance(state.get('last_cayley_research'), dict):
    state['last_cayley_research'].pop('public_lease', None)

preflight = json.loads((root / 'proposal-preflight/proposal-patch-receipt.json').read_text())
intent = {
    'kind': 'community_problem_proposal',
    'prepared_at_utc': now,
    'target': 'mo-474969',
    'worker': 'w03',
    'run_id': run_id,
    'worker_generation': 6,
    'target_generation': 2,
    'scope': 'Exactly content/proposals/mo-474969.json; no Lean submission before catalog and statement admission.',
    'head_repository': 'tharunekam/open-math-agents',
    'head_branch': 'math-fleet/proposal/mo-474969-924dd6484693',
    'base_repository': 'lefttosolve2/open-math-agents',
    'base_branch': 'main',
    'checked_base_sha': preflight['canonical_base_commit'],
    'proposal_path': preflight['exact_proposal_path'],
    'proposal_sha256': preflight['proposal_sha256'],
    'patch_sha256': preflight['patch_sha256'],
    'title': 'Problem proposal: A binomially weighted product inequality for factorial ratios',
    'body_sha256': hashlib.sha256((root.parent / 'mo474969/PROPOSAL_PR_BODY.md').read_bytes()).hexdigest(),
    'status': 'prepared_not_published',
    'upstream_pr': None,
    'proof_packet_commit': parent,
    'official_oma_verdict': None,
    'catalog_admitted': False,
    'reconcile_before_retry': True,
}
(root / 'PROPOSAL_PUBLICATION_INTENT.json').write_text(json.dumps(intent, indent=2) + '\n')

state['active_run'] = dict(lease, worker_generation=6, target_generation=2,
    acquisition_commit='5bb944348719609ef7063bf26b3a66b5f00b6ac0',
    target_claim_commit='157821c139b5e06c9a3e13a830ff93787a3859eb',
    verified_control_head=fence['head'])
state['active_target'] = 'mo-474969'
state['current_run_path'] = run_path
state['updated_at'] = now
state['status'] = 'existing_proposal_publication_in_progress'
state['next_action'] = 'Publish the single-file MO474969 proposal through a working GitHub session; reconcile its exact branch/PR on timeout. Community admission and statement merge precede official Lean proof submission. Do not restore held H4/graph publisher markers or duplicate existing proofs.'
state['brave_publication_resume'] = {
    'run_id': run_id,
    'run_path': run_path,
    'proposal': intent,
    'browser_observation': 'Requested local Brave control bootstrap returned: Browser access requires the originating browser context. No local tab or signed-in session was observed; waiting for originating Brave extension context. No cloud browser substituted.',
    'fork_observation': 'Connector reported push permission. Current main:FLEET_SETUP.md records fork Actions disabled. Direct actions settings reads are unavailable to the connector.',
    'new_admission': {
        'canonical_base': 'f2d2c301544a924ff26b152457327b0ca0293779',
        'canonical_head': 'd5709df4bc50c15201ddf2692c2ad1e415608990',
        'w03_reduction_obligations': 17,
        'w03_changed_root_statements': 16,
        'new_proof_route_found': False,
        'research_candidate': 'oeis-a123365.R1.H2.R1.H1',
        'candidate_claimed': False,
        'prior_research_must_be_preserved': True,
        'report': run_path + '/new-admission/admission-summary.json'
    },
    'new_upstream_prs': 0,
    'new_upstream_merges': 0,
}
(root / 'STATE.json').write_text(json.dumps(state, indent=2) + '\n')

selected = [
    'prepare_control.py', 'refresh_proposal.py', 'prepare_checkpoint.py',
    'w03-packet-fence-audit.json', 'fork-preflight.json',
    'PROPOSAL_PUBLICATION_INTENT.json', 'pending-open-rejections.json',
    'control-acquire/readback.json', 'control-heartbeat-1329/readback.json',
    'control-heartbeat-1330/readback.json', 'control-take-proposal/readback.json',
    'proposal-preflight/proposal-patch-receipt.json', 'proposal-preflight/proposal.patch',
    'proposal-preflight/proposal-check.stdout', 'proposal-preflight/proposal-check.stderr',
    'new-admission/admission-summary.json', 'new-admission/changed-roots.json',
    'new-admission/a123365-live.json', 'new-admission/a123365-prs.json',
    'new-admission/a123365-sources.json', 'new-admission/occupied-reductions.json',
]
files = []
for local, remote in [(root/'STATE.json', worker_path+'/STATE.json')] + [(root/f, run_path+'/'+f) for f in selected]:
    raw = local.read_bytes()
    content = raw.decode('utf-8')
    files.append({'path': remote, 'content': content, 'mode': '100644', 'type': 'blob', 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw), 'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()})
payload = {'parent': parent, 'base_tree': tree, 'files': files, 'run_id': run_id, 'run_path': run_path}
(root / 'checkpoint-payload.json').write_text(json.dumps(payload) + '\n')
print(json.dumps({'parent': parent, 'base_tree': tree, 'files': len(files), 'bytes': sum(f['bytes'] for f in files), 'run_path': run_path}))
