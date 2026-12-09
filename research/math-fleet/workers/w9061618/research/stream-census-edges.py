"""Resume the original enumeration in bounded memory, storing one witness row at a time."""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sqlite3
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('original',type=Path);parser.add_argument('previous',type=Path)
parser.add_argument('out',type=Path);parser.add_argument('depth',type=int)
parser.add_argument('--prune-large-orbits',action='store_true',
    help='use prefix lower bounds for large color classes, preserving first minimizing order')
args=parser.parse_args()
out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
loader=importlib.util.spec_from_file_location('capture',Path(__file__).with_name('make-census-edges.py'))
module=importlib.util.module_from_spec(loader);loader.loader.exec_module(module)
scanner=module.canonicalizer(args.original).split("import { writeFileSync }")[0]
if args.prune_large_orbits:
    anchor='  let best = null;'
    assert scanner.count(anchor)==1
    accelerator=Path(__file__).with_name('canonical-large-orbit.js').read_text()
    scanner=accelerator+'\n'+scanner.replace(anchor,
        '  if (groups.some(group => group.length >= 7)) return canonicalLargeOrbit(blocks,supports,inc,groups);\n'+anchor)
scanner+="""
import { createReadStream } from 'node:fs';
import { createInterface } from 'node:readline';
for await (const line of createInterface({input:createReadStream(process.argv[2]),crlfDelay:Infinity})) {
  const [i,p]=JSON.parse(line);
  const records=[];
  for (const c of extensions(p)) {
    const [id,model,order]=canonical(c);
    records.push([c.at(-1),order,id,model]);
  }
  if (!process.stdout.write(JSON.stringify([i,p,records])+'\\n')) {
    await new Promise(done=>process.stdout.once('drain',done));
  }
}
"""
def compact(x):return json.dumps(x,separators=(',',':'))
def original_models(filename):
    # Older runs placed the complete list of previous parents after the models.
    # Reading only the first JSON member avoids materializing the former edges.
    if filename.suffix=='.ndjson':
        with filename.open() as f:
            for line in f: yield json.loads(line)
        return
    with filename.open('rb') as f:
        prefix=bytearray()
        while b'],"parents":' not in prefix:
            chunk=f.read(131072)
            if not chunk:raise ValueError('original rank metadata missing')
            prefix.extend(chunk)
        raw=prefix.split(b'],"parents":',1)[0]+b']}'
        for model in json.loads(raw)['models']:yield model

db=sqlite3.connect(out/'ledger.sqlite')
db.executescript("""pragma journal_mode=WAL;
create table if not exists models (id text primary key, pos integer unique, model text not null);
create table if not exists parents (idx integer primary key, model text, edges text, total integer);
create table if not exists provenance (name text primary key, value text);
""")
for name,value in [('original',sha256(args.original.read_bytes()).hexdigest()),
                   ('previous',sha256(args.previous.read_bytes()).hexdigest()),('rank',str(args.depth))]:
    db.execute('insert or ignore into provenance values (?,?)',(name,value))
    assert db.execute('select value from provenance where name=?',(name,)).fetchone()[0]==value
db.commit()
done=db.execute('select count(*) from parents').fetchone()[0]
assert db.execute('select coalesce(max(idx),-1)+1 from parents').fetchone()[0]==done
count=db.execute('select count(*) from models').fetchone()[0]
with tempfile.TemporaryDirectory(dir=out) as tmp:
    script=Path(tmp)/'scan.mjs';script.write_text(scanner)
    inputs=Path(tmp)/'remaining.ndjson'
    total=0
    with inputs.open('w') as f:
        for i,p in enumerate(original_models(args.previous)):
            if i>=done:f.write(compact([i,p])+'\n')
            total=i+1
    child=subprocess.Popen(['node','--max-old-space-size=128',str(script),str(inputs)],stdout=subprocess.PIPE,text=True)
    try:
        for line in child.stdout:
            i,p,records=json.loads(line);assert i==done
            edges=[]
            for m,order,key,model in records:
                serialized=compact(model)
                inserted=db.execute('insert or ignore into models values (?,?,?)',(key,count,serialized)).rowcount
                if inserted:count+=1
                else:assert db.execute('select model from models where id=?',(key,)).fetchone()[0]==serialized
                edges.append([m,order])
            db.execute('insert into parents values (?,?,?,?)',(i,compact(p),compact(edges),len(edges)))
            done+=1
            if done%256==0:db.commit()
            if done%10000==0:print(done,total,count,flush=True)
        exit_code=child.wait()
        if exit_code:raise RuntimeError(f'original enumeration process exited {exit_code} at parent {done}')
    finally:
        if child.poll() is None:child.terminate(); child.wait()
        db.commit()
assert done==total
with (out/'models.ndjson').open('w') as f:
    for row in db.execute('select model from models order by pos'):f.write(row[0]+'\n')
with (out/'parents.ndjson').open('w') as f:
    for p,e in db.execute('select model,edges from parents order by idx'):f.write('['+p+','+e+']\n')
summary=dict(rank=args.depth,parents=done,models=count,edges=db.execute('select sum(total) from parents').fetchone()[0])
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(summary,flush=True)
