"""Regenerate each pinned model's ledger and validate its translation obstruction in physical coordinates."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import base64
import struct
import zlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
N = 2187

def need(ok, message):
    if not ok:
        raise ValueError(message)

def add(a, b):
    out, unit = 0, 1
    while a or b:
        out += ((a % 3 + b % 3) % 3) * unit
        a, b, unit = a // 3, b // 3, unit * 3
    return out

def validate_edge(flags, w, D, absolute, conditional):
    f, g, t = [w[k] for k in ('source', 'target', 'shift')]
    need(0 <= f < 3481 and 0 <= g < 3481 and 0 <= t < N, 'plane labels')
    def status(f, p):
        need(0 <= p < N, 'physical point')
        return flags[f*N+p]
    X = w['source_common']
    need(len(set(X)) == len(X) >= 3, 'distinct common points')
    for p in X:
        need(status(f,p) == status(g,add(p,t)) == 1, 'common membership')
    if len(X) < 4:
        h,s = w['nonlinearity_fragment'],w['source_to_nonlinearity_shift']
        if h >= 0:
            need(0 <= h < 3481 and 0 <= s < N, 'auxiliary translation')
            need(sorted(status(h,add(p,s)) for p in X)==[1,1,2], 'two in and one out')
        else:
            d=w['forbidden_line_axis']
            axes=set()
            for p in X:
                for q in X:
                    if p!=q:
                        raw=add(p,add(q,q))
                        axes.add(min(raw,add(raw,raw)))
            need(d in axes, 'actual projective pair direction')
            total=add(add(X[0],X[1]),X[2])
            i=d*N+total
            need(D[d]>=0 and D[d]!=total or ((absolute[i//8]|conditional[i//8])>>(i%8))&1, 'incompatible signed line')


def validate_graph(flags, result, D, absolute, conditional):
    def trace(path):
        f,p=path['seed']
        need(0<=p<N and 0<=f<3481 and flags[N*f+p]==1,'starting physical membership')
        for e in path['edges']:
            validate_edge(flags,e,D,absolute,conditional)
            a,b,t=e['source'],e['target'],e['shift']
            if e['reverse']:
                a,b,t=b,a,add(t,t)
            need(f==a,'consecutive translated planes')
            f,p=b,add(p,t)
        return [f,p]
    if result['type']=='exterior':
        f,p=trace(result['path'])
        need([f,p]==result['target'] and flags[N*f+p]==2,'incompatible exterior')
    elif result['type']=='capacity':
        f=result['plane']
        points={m['point'] for m in result['members'] if trace(m['path'])==[f,m['point']]}
        need(len(points)>=28,'too many distinct mandatory points')
    elif result['type']=='bounded':
        if result['new_members']:
            f,p=trace(result['path'])
            need(result['first_new']==[f,p] and flags[N*f+p]==0,'new positive incidence')
    else:
        raise ValueError('unknown proof')

def run():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--work', required=True, type=Path)
    p.add_argument('--shared-input', type=Path, help='Previously reconstructed geometry.bin, labels.bin, flags.bin and raw-mask-baseline.bin')
    p.add_argument('--certificate', type=Path, help='Replay existing witnesses without scanning')
    p.add_argument('values', type=int, nargs='*')
    args=p.parse_args()
    args.work.mkdir(parents=True,exist_ok=True)
    base=args.shared_input or args.work
    if not args.shared_input:
        subprocess.run(['node',str(HERE/'reconstruct-1996-incidence-input.mjs'),str(base)],check=True)
    projector=args.work/'project-conditional'
    subprocess.run(['g++','-O2','-std=c++17',HERE/'project-1996-conditional-pencils.cpp','-o',projector],check=True)
    finder=args.work/'propagate-rare-plane-identities'
    if args.certificate:
        archive=json.loads(args.certificate.read_bytes())
        evidence={r['template']:r for r in archive['models']}
    else:
        subprocess.run(['g++','-O2','-std=c++17',HERE/'propagate-rare-plane-identities.cpp','-o',finder],check=True)
    entry=json.loads((HERE/'absolute-signed-623267.json').read_bytes())
    absolute=zlib.decompress(base64.b64decode(entry['bitmask_zlib_base64']))
    need(sha256(absolute).hexdigest()=='d82cd5f5c62bc423619961b04da3004130856650a7b80162ad89501b7c71679f','absolute signed exclusions')
    abs_path=args.work/'absolute-623267.bin'
    abs_path.write_bytes(absolute)
    models=json.loads((HERE/'vector-1297-rare-models.json').read_bytes())
    for m in models:
        t,k=m['t'],m['template']
        if t==1996 or (args.values and t not in args.values): continue
        spec=json.loads((HERE/f'vector-1297-{t}-shared-pencil-mask.json').read_bytes())
        reference=next(r for r in spec['models'] if r['model']==k)
        need(reference['active_table']==m['table'], 'matching signed model')
        table=args.work/'model.tsv'
        table.write_text(''.join(f'{d} {s}\n' for d,s in m['table']))
        subprocess.run([projector,base/'geometry.bin',base/'labels.bin',base/'flags.bin',base/'raw-mask-baseline.bin',args.work,table],check=True,stdout=subprocess.DEVNULL)
        source=args.work/'model-conditional-projected-flags.bin'
        flags=source.read_bytes()
        digest=sha256(flags).hexdigest()
        need(len(flags)==N*3481 and digest==reference['physical_flags_sha256'],'recorded physical ledger')
        cond_path=args.work/'model-conditional-forbidden-sums.bin'
        conditional=cond_path.read_bytes()
        need(sha256(conditional).hexdigest()==reference['model_mask_sha256'],'individual conditional signed mask')
        D=list(struct.unpack('<2187h',(base/'geometry.bin').read_bytes()[:N*2]))
        for d,z in m['table']:
            D[d]=D[add(d,d)]=z
        if args.certificate:
            rec=evidence[k]
            need(rec['flag_sha256']==digest and rec['t']==t,'correct hypothesis')
            w=rec['witness']
        else:
            w=json.loads(subprocess.run([finder,source,base/'geometry.bin',table,abs_path,cond_path],check=True,capture_output=True).stdout)
        validate_graph(flags,w,D,absolute,conditional)
        rec={'t':t,'template':k,'flag_sha256':digest,'witness':w}
        (args.work/f'translate-{k}.json').write_text(json.dumps(rec)+'\n')
        print(json.dumps(rec,separators=(',',':')),flush=True)

if __name__=='__main__':
    run()
