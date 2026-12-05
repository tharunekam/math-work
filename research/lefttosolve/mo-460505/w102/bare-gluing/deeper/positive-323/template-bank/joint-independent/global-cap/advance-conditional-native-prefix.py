"""Advance previously unresolved specimen-323 native prefixes using independent physical incidence."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import subprocess
import sys

def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def table(rows):
    return ''.join(' '.join(map(str,[r['support'],r['id'],*(v for cell in r['cells'] for v in cell)]))+'\n' for r in rows)

def main(src,matrices,dest,requested):
    dest.mkdir(parents=True,exist_ok=True)
    source=json.loads((src/'root99.json').read_text())
    initial=json.loads((src/'three-domains.json').read_text())['prefixes'][0]['fixed']
    if sha(src/'rootb-physical.bin')!='69e2de41c65c2af1c0fb6bb33ba7d3158caf9ffbbaa1fbd6bfc8e6dc12d0120e':
        raise ValueError('Incorrect fixed native root')
    models={}
    for line in (src/'initial-root10-options.txt').read_text().splitlines():
        s,i,*cells=map(int,line.split())
        models[s,i]={'support':s,'id':i,'cells':list(zip(cells[::2],cells[1::2]))}
    def record(path,obj):
        tmp=path.with_suffix('.part')
        tmp.write_text(json.dumps(obj,separators=(',',':'))+'\n');tmp.replace(path)
    def read_around(row):
        ident=row['i']
        if ident not in requested:return
        out=dest/f'{ident}-result.json'
        if out.exists():return
        with TemporaryDirectory(prefix=f'{ident}-',dir=src) as td:
            d=Path(td)
            def stages(prior,qs,label,n,expected=None):
                h=d/f'{label}-table';h.write_text(table(qs));log=[]
                for step in range(n):
                    next_path=d/f'{label}-{step}'
                    proc=subprocess.run([str(src/'independent-stage-with-joins'),str(matrices/'geometry.bin'),
                              str(prior)+'-keys.bin',str(prior)+'-flags.bin',str(h),str(next_path)],check=True,text=True,capture_output=True)
                    stats=json.loads(proc.stdout);log.append(stats)
                    if stats.get('contradiction'):return None,log,stats
                    ph=Path(str(next_path)+'-physical.bin')
                    digest=sha(ph);stats['physical_sha256']=digest
                    if prior.parent==d and prior.name.startswith(label+'-'):
                        for path in d.glob(prior.name+'-*.bin'):path.unlink()
                    prior=next_path
                    if expected==digest or (not stats['merges'] and not stats['new_forced_labels']):break
                if expected and digest!=expected:
                    raise ValueError((ident,label,expected,digest))
                return prior,log,None
            def screen(state,qs,label):
                rows=d/f'{label}-rows';rows.write_text(table(qs))
                p=subprocess.run([str(src/'native-domain-scoring'),str(state)+'-physical.bin',str(rows),
                                str(src/'initial-root10-options.txt')],text=True,capture_output=True,check=True)
                return json.loads(p.stdout)
            fixed=[*initial,row['model']]
            root,log,dead=stages(src/'rootb',fixed,'second',4,row['sha'])
            if dead:
                record(out,{'specimen':323,'second_id':ident,'pair_stages':log,'result':'physical_contradiction'});return
            domain=screen(root,fixed,'second')
            smallest,_,children=min(domain['domains'],key=lambda a:(len(a[2]),a[0]))
            summary={'specimen':323,'second_id':ident,'fixed':fixed,'parent_sha':row['sha'],'pair_stages':log,
                     'compulsory_support':smallest,'child_ids':children,'physical_domain':domain}
            if len(children)>12:
                summary['result']='bounded_open';record(out,summary);return
            results=[]
            for cid in children:
                cf=dest/f'{ident}-{smallest}-{cid}.json'
                if cf.exists():
                    results.append(json.loads(cf.read_text()));continue
                qs=[*fixed,models[smallest,cid]]
                new,progress,conflict=stages(root,qs,'third-'+str(cid),3)
                report={'third':[smallest,cid],'third_stages':progress}
                if conflict:
                    report.update(result='physical_contradiction',contradiction=conflict)
                else:
                    remaining=screen(new,qs,'third-scan')
                    axis,_,choices=min(remaining['domains'],key=lambda a:(len(a[2]),a[0]))
                    report.update(result='empty_fourth' if not choices else 'bounded_open',
                                  smallest_support=axis,remaining=choices,physical_domain=remaining)
                record(cf,report);results.append(report)
                if new:
                    for path in d.glob(new.name+'-*.bin'):path.unlink()
            summary['result']='bounded_open' if any(r['result']=='bounded_open' for r in results) else 'complete_second_exclusion'
            summary['third_results']=[{k:r[k] for k in ('third','result','smallest_support','remaining') if k in r} for r in results]
            record(out,summary)
    inputs={x['i']:x for x in source}
    for n in requested:
        read_around(inputs[n])
        d=json.loads((dest/f'{n}-result.json').read_text())
        print(json.dumps({'second_id':n,'result':d['result'],'third_options':d.get('child_ids',[])}),flush=True)

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve(),list(map(int,sys.argv[4:])))
