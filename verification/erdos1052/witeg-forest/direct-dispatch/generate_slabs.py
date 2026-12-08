"""Generate compositional Lean certificates for every slab in a dispatcher trace."""
import argparse
import json
from pathlib import Path


def parts(limit, tags):
    ds = [1]
    for q in reversed(tags):
        ds += [q*d for d in ds if q*d < limit]
    return ds


def donor(value, exponent_base):
    return (value >= 2100 and value != exponent_base
            and all((value+1) % b for b in [3,5,7,19])
            and all(pow(b, value-1, value) == 1 for b in [2,3,5,7,11]))


def evaluate_part(limit, exponent_base, part):
    v = part
    hits = []
    while v < limit:
        p = 2 ** ((limit//v).bit_length()) * v - 1
        if limit <= p < 2*limit and donor(p,exponent_base):
            hits.append((p,part))
        v *= exponent_base
    return hits


def natural_list(numbers):
    return '['+','.join(map(str,numbers))+']'


def pair_list(pairs):
    return '['+','.join(f'({p},{d})' for p,d in pairs)+']'


def slab_name(limit,tags):
    return 'slab_'+str(limit)+'_'+('_'.join(map(str,tags)) or 'nil')


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('trace',type=Path)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--part-chunk-size',type=int,default=80)
    parser.add_argument('--slab-chunk-size',type=int,default=80)
    args=parser.parse_args()
    trace=json.loads(args.trace.read_text()); out=args.directory; w=trace['config']['w']
    assert w>=2 and args.part_chunk_size>=1 and args.slab_chunk_size>=1
    ns='WitegSlabs'+str(w); prefix='WitegRejectedSlabs'+str(w)
    header='set_option maxRecDepth 200000\nset_option maxHeartbeats 4000000\n\nnamespace '+ns+'\nopen WitegSlabCertificates WitegFiniteAbundance WitegDonorFilter\n\n'
    work={}; slabs=[]
    for slab in trace['slabs']:
        l,t=slab['L'],slab['tags']
        if l <= 0 or any(tag <= 0 for tag in t): raise ValueError('expected a positive dyadic cutoff and positive divisor tags')
        ds=parts(l,t)
        for d in ds:
            if (l,d) not in work: work[l,d]=evaluate_part(l,w,d)
        assert list(map(tuple,slab['pairs'])) == sum((work[l,d] for d in ds),[]),slab
        slabs.append((l,t,ds,slab['pairs']))
    print(len(slabs),'slabs',len(work),'unique divisor scans',sum(len(ds) for _,_,ds,_ in slabs),'total divisor scans')
    chunks={}
    for i,(l,d) in enumerate(sorted(work)):
        name=prefix+'Part'+str(i//args.part_chunk_size)
        chunks.setdefault(name,[]).append(f'theorem part_{l}_{d} : scanPart {l} {w} {d} = {pair_list(work[l,d])} := by exact Eq.refl _')
    def save(name,imports,body):
        lines=['module']+['public import '+mod for mod in imports]+['@[expose] public section', header]+body+['','end '+ns,'']
        (out/(name+'.lean')).write_text('\n'.join(lines))
    manifests=[list(chunks)]
    for name,lines in chunks.items(): save(name,['WitegSlabCertificates'],lines)
    all_parts=list(chunks); chunks={}
    for i,(l,t,ds,pairs) in enumerate(slabs):
        name=prefix+'Chunk'+str(i//args.slab_chunk_size)
        term=f'(done (scanPart {l} {w}))'
        for d in reversed(ds):term=f'(step part_{l}_{d} {term})'
        chunks.setdefault(name,[]).append(
            f'theorem {slab_name(l,t)} : slabCandidates {l} {w} {natural_list(t)} (permitted {w}) = {pair_list(pairs)} :=\n'
            f'  assemble (ds := {natural_list(ds)}) rfl {term}\n')
    for name,lines in chunks.items():save(name,all_parts,lines)
    manifests.append(list(chunks)); (out/(prefix+'.lean')).write_text('module\n'+''.join('public import '+mod+'\n' for mod in chunks))
    manifests.append([prefix])
    (out/(prefix+'.json')).write_text(json.dumps(manifests)+'\n')

if __name__=='__main__':main()
