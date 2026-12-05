"""Regenerate each pinned model's ledger and validate its translation obstruction in physical coordinates."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import struct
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

def validate(flags, w):
    f, g, t = [w[k] for k in ('source', 'target', 'shift')]
    need(0 <= f < 3481 and 0 <= g < 3481 and 0 <= t < N, 'plane labels')
    def status(f, p):
        need(0 <= p < N, 'physical point')
        return flags[f*N+p]
    X = w['source_common']
    need(len(set(X)) == len(X) >= 3, 'distinct common points')
    for p in X:
        need(status(f,p) == status(g,add(p,t)) == 1, 'common membership')
    need(len(X)==3,'triple forces a line')
    axes=set()
    for p in X:
        for q in X:
            if p!=q:
                v=add(p,add(q,q))
                axes.add(min(v,add(v,v)))
    total=add(add(X[0],X[1]),X[2])
    need(min(axes)==w['d'] and total==w['t'],'signed orbit from physical line')
    a,b = w['source_positive_target_exterior'], w['target_positive_source_exterior']
    need(a >= 0 or b >= 0, 'conflict required')
    if a >= 0:
        need(status(f,a)==1 and status(g,add(a,t))==2, 'first conflict')
    if b >= 0:
        need(status(g,b)==1 and status(f,add(b,add(t,t)))==2, 'reverse conflict')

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
    finder=args.work/'infer-rare-intersection-lines'
    if args.certificate:
        archive=json.loads(args.certificate.read_bytes())
        evidence={r['template']:r for r in archive['models']}
    else:
        subprocess.run(['g++','-O2','-std=c++17',HERE/'infer-rare-intersection-lines.cpp','-o',finder],check=True)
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
        if args.certificate:
            rec=evidence[k]
            need(rec['flag_sha256']==digest and rec['t']==t,'correct hypothesis')
            w=rec['witness']
        else:
            w=json.loads(subprocess.run([finder,source],check=True,capture_output=True).stdout)
        D=list(struct.unpack('<2187h',(base/'geometry.bin').read_bytes()[:4374]))
        for d,z in m['table']:
            D[d]=D[add(d,d)]=z
        new=[]; known=[]; contradictions=[]
        extra={}
        for line in w['lines']:
            validate(flags,line)
            d,z=line['d'],line['t']
            axes={min(v,add(v,v)) for v in [d,add(d,z),add(d,add(z,z))]}
            if any(D[v]>=0 and D[v]!=z for v in axes):
                contradictions.append([d,z,'assigned'])
            if any(v in extra and extra[v]!=z for v in axes):
                contradictions.append([d,z,'forced'])
            for v in axes:
                extra[v]=z
            (known if all(D[v]==z for v in axes) else new).append([d,z])
        w['new_signed_orbits']=new
        w['already_assigned_signed_orbits']=known
        w['incompatible_assignments']=contradictions

        rec={'t':t,'template':k,'flag_sha256':digest,'witness':w}
        (args.work/f'translate-{k}.json').write_text(json.dumps(rec)+'\n')
        print(json.dumps(rec,separators=(',',':')),flush=True)

if __name__=='__main__':
    run()
