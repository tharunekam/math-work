import datetime
import hashlib
import json
import pathlib
import subprocess

here = pathlib.Path(__file__).resolve().parent
source = here / 'cayley_layers.cpp'
binary = here / 'cayley_layers'
subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(binary)],check=True)
# Independently written Python enumerator already explored 2..43. Compare every layer,
# including the n=2 duplicate-generator boundary, before extending the computation.
old = here.parent / 'after-cover-scout/mo515077-bounded-results.jsonl'
expected = {d['n']:d for d in map(json.loads,old.read_text().splitlines())}
small = subprocess.run([str(binary),'2','43'],check=True,capture_output=True,text=True)
for line in small.stdout.splitlines():
    got=json.loads(line)
    assert got['layers']==expected[got['n']]['layers']
(here/'crosscheck-2-43.jsonl').write_text(small.stdout)
print('All 42 independently computed layer sequences agree; extending 44..200.',flush=True)
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
with (here/'exploration-44-200.jsonl').open('w') as output:
    run=subprocess.run(['nice','-n','10',str(binary),'44','200'],stdout=output,text=True)
rows=[json.loads(x) for x in (here/'exploration-44-200.jsonl').read_text().splitlines()]
receipt={
    'scope':'Exact finite computational exploration; not a Lean proof or official acceptance.',
    'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
    'started_at':started,
    'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'exit_code':run.returncode,
    'first':rows[0]['n'] if rows else None,
    'last':rows[-1]['n'] if rows else None,
    'cases':len(rows),
    'counterexamples':[x for x in rows if x['violation'] is not None],
    'independent_small_crosscheck_cases':42,
    'all_expected_group_orders_match':all(x['size']==x['expected_size'] for x in rows)
}
(here/'exploration-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
if run.returncode not in (0,2): raise SystemExit(run.returncode)
