"""Select an original-row ordering for cross-world propagation and remap every emitted hint back to its source row."""
import argparse,collections,hashlib,json,lzma,random,subprocess,sys,tempfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for name in ['cnf','seeds','trees','pool','seed_schedule','out']:parser.add_argument(name,type=Path)
a=parser.parse_args();a.out.mkdir(exist_ok=True)
actual=[line for line in a.cnf.read_text().splitlines() if line and line[0] not in 'pc']
pool=list(map(int,a.pool.read_text().split()));waves=json.loads(lzma.decompress(a.seed_schedule.read_bytes()))[0]
history=collections.defaultdict(list)
for wave,visits in enumerate(waves):
    for k in visits:history[k].append(wave)
def median(seq):return seq[len(seq)//2]
def rngorder(k):
    rng=random.Random(k);o=pool.copy();rng.shuffle(o);return o
strategies={'reverse':list(reversed(pool)), 'first':sorted(pool,key=lambda k:(history[k][0],k)),
    'mean':sorted(pool,key=lambda k:(sum(history[k])/len(history[k]),k)),
    'median':sorted(pool,key=lambda k:(median(history[k]),k)),
    'frequency':sorted(pool,key=lambda k:(-len(history[k]),k)),
    'width':sorted(pool,key=lambda k:(len(actual[k].split()),history[k][0],k)),
    'last':sorted(pool,key=lambda k:(history[k][-1],history[k][0],k)),
    'first_frequency':sorted(pool,key=lambda k:(history[k][0],-len(history[k]),k)),
    'first_last':sorted(pool,key=lambda k:(history[k][0],history[k][-1],k)),
    'random7':rngorder(7),'random107':rngorder(107)}
program=Path(__file__).resolve().parent.parent/'trim_waves.py'
results=[]
def save(): (a.out/'order-comparison.json').write_text(json.dumps(results,indent=2)+'\n')
with tempfile.TemporaryDirectory() as work:
    folder=Path(work)
    for label,perm in strategies.items():
        assert sorted(perm)==sorted(pool)
        virtual=folder/'permuted.cnf'
        virtual.write_text(f'p cnf 1040 {len(perm)}\n'+'\n'.join(actual[k] for k in perm)+'\n')
        inputs=folder/'cores.txt';inputs.write_text(' '.join(map(str,range(len(perm))))+'\n'*1899)
        output=folder/'generated'
        runner=subprocess.run([sys.executable,str(program),str(virtual),str(a.seeds),str(a.trees),str(inputs),str(output)],capture_output=True,text=True)
        if runner.returncode:raise RuntimeError(runner.stderr[-450:])
        source=json.loads((output/'summary.json').read_bytes());virtual_steps=json.loads(lzma.decompress((output/'schedule.json.xz').read_bytes()))[0]
        real=[[perm[k] for k in sched] for sched in virtual_steps]
        for orig_sched,perm_sched in zip(real,virtual_steps,strict=True):
            assert all(actual[j]==actual[perm[k]] for j,k in zip(orig_sched,perm_sched,strict=True))
        payload=json.dumps([real],separators=(',',':')).encode()
        rows=source['totals'];record={'label':label,'counts':rows,'waves':len(real),'schedule_sha256':hashlib.sha256(payload).hexdigest()}
        candidate=(rows['selected_visits'],rows['selected_world_inferences'])
        if not results or candidate<min((x['counts']['selected_visits'],x['counts']['selected_world_inferences']) for x in results):
            (a.out/'schedule.json.xz').write_bytes(lzma.compress(payload,preset=6))
            (a.out/'pool-order.txt').write_text(' '.join(map(str,perm))+'\n')
            (a.out/'best.json').write_text(json.dumps(record,indent=2)+'\n')
        results.append(record);save();print(label,rows['selected_visits'],rows['selected_world_inferences'],len(real),flush=True)
