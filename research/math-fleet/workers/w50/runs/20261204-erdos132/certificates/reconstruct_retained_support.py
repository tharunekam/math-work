"""Reconstruct all ordinary Lean files behind the 111-root geometric/terminal support."""
import argparse,hashlib,io,json,re,shutil,subprocess,sys,tarfile
from pathlib import Path


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ['ordinary','objects','expected','work']:
        ap.add_argument(n,type=Path)
    a=ap.parse_args();src=a.ordinary.resolve();out=a.work.resolve();out.mkdir(exist_ok=True,parents=True)
    created=out/'generated';created.mkdir(exist_ok=True)
    def run(script,*args):
        subprocess.run([sys.executable,str(src/script),*map(str,args)],check=True)
    cells=src/'canonical-projection-cells.tsv.xz'
    run('emit_projection_data_pages.py',cells,created)
    run('emit_projection_cells.py',cells,created,'--shards','8')
    run('emit_join_catalogue.py',src/'reduced-sp.tsv.xz',src/'triangle-witnesses.xz',created,'--shards','12')
    run('emit_periodic_columns.py',created/'AllProfileColumns.lean','--split-dir',created)
    expected=json.loads(a.expected.read_bytes())
    source={}
    for obj in a.objects.glob('*.olean'):
        name=obj.stem; candidates=[created/(name+'.lean'),src/(name+'.lean')]
        pick=next((f for f in candidates if f.is_file() and sha(f)==expected.get(f.name)),None)
        if pick is None:
            raise ValueError(f'no byte-exact source for {name} '+str([(str(f),sha(f)) for f in candidates if f.is_file()]))
        source[name]=pick
    ordered=[]; visited=set()
    def visit(n,active):
        if n in visited:return
        if n in active:raise ValueError('cyclic proof source '+n)
        for dep in re.findall(r'^(?:public )?import ([A-Z][A-Za-z0-9]*)$',source[n].read_text(),re.M):
            if dep=='Init':continue
            if dep not in source:raise ValueError(f'missing original dependency {dep} of {n}')
            visit(dep,active|{n})
        ordered.append(n);visited.add(n)
    for n in sorted(source):visit(n,set())
    hashes={n+'.lean':sha(f) for n,f in sorted(source.items())}
    info={'sources':len(source),'topological_order':ordered,'sha256':hashes,
      'producer_geometry':47507672193,'producer_terminal':47504629578,'producer_fixed_support':47514128308}
    manifest=out/'retained-support-source.json';manifest.write_text(json.dumps(info,indent=2)+'\n')
    def put(tf,name,bytes_):
        i=tarfile.TarInfo(name);i.mtime=0;i.size=len(bytes_);tf.addfile(i,io.BytesIO(bytes_))
    packet=out/'original-retained-support.tar.xz'
    with tarfile.open(packet,'w:xz',preset=4) as tf:
        put(tf,'retained-support-source.json',manifest.read_bytes())
        for n,f in sorted(source.items()):put(tf,'source/'+n+'.lean',f.read_bytes())
    with tarfile.open(packet,'r:xz') as tf:
        assert all(hashlib.sha256(tf.extractfile('source/'+name).read()).hexdigest()==h for name,h in hashes.items())
    print(len(source),'byte-exact and topologically complete ordinary Lean proof sources;',sha(packet),packet.stat().st_size,flush=True)


if __name__=='__main__':main()
