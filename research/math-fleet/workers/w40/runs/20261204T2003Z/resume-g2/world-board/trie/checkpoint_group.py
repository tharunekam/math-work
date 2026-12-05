"""Generate a kernel certificate by materializing the actual trie at each group of scheduled geometric clauses."""
import argparse
from hashlib import sha256
import json,lzma
from pathlib import Path


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('schedule',type=Path);parser.add_argument('group',type=int);parser.add_argument('out',type=Path)
    parser.add_argument('--chunk',type=int,default=32);args=parser.parse_args()
    if args.chunk<=0:parser.error('chunk size must be positive')
    summary=json.loads((args.schedule/'summary.json').read_bytes());archive=(args.schedule/'schedule.json.xz').read_bytes()
    assert sha256(archive).hexdigest()==summary['archive_sha256'] and summary['width']==64
    raw=lzma.decompress(archive);assert sha256(raw).hexdigest()==summary['schedule_sha256']
    g=args.group;waves=json.loads(raw)[g];ids=[i for wave in waves for i in wave]
    stats=summary['group_statistics'][g];w=stats['worlds'];assert len(ids)==stats['selected_visits']
    name=f'W40TrieGroup{g}'
    lines=['import TrieCheckpoint',f'namespace {name}',
           'open W40PackedBoard W40SharedWorlds W40SharedGeometry W40Joint W40TrieCheckpoint']
    opts=['set_option maxRecDepth 100000 in','set_option maxHeartbeats 80000000 in']
    def cache(n,expr):
        lines.extend([*opts,f'def {n} : {{b : Board // {expr} = b}} := by','  refine ⟨?value, ?eq⟩',
                      '  case eq => conv => lhs; reduce'])
    cache('initial',f'populate (members {g}) 0 ⟨size (members {g}),.empty⟩')
    lines.append(f'def c0 := seeded (members {g}) initial')
    n=0
    for offset in range(0,len(ids),args.chunk):
        n+=1
        lines.append(f'def ids{n} : List Nat := '+str(ids[offset:offset+args.chunk]))
        cache(f's{n}',f'sweep (ids{n}.map rule) (2^{w}-1) c{n-1}.val')
        lines.append(f'def c{n} := next c{n-1} ids{n} (2^{w}-1) s{n}')
    lines+= [*opts,f'theorem width_eq : size (members {g}) = {w} := by decide +kernel',
             *opts,f'theorem closed : conflicts c{n}.val 1040 &&& (2^{w}-1) = 2^{w}-1 := by decide +kernel',
             f'theorem outcome {{i : Nat}} (hi : i < 1899) (inGroup : i/64={g}) {{h : W40Coloring.Coloring}}',
             '    (a : W40Reflection.Holds h (W40PairData.cube (W40PairData.left (W40FullPairs.record i))))',
             '    (b : W40Reflection.Holds (W40Reflection.mirror h) (W40PairData.cube (W40PairData.right (W40FullPairs.record i)))) :',
             f'    W40Reflection.Target h := W40TrieCheckpoint.target hi inGroup c{n} width_eq closed a b',
             f'end {name}',f'#print axioms {name}.closed',f'#print axioms {name}.outcome']
    args.out.write_text('\n'.join(lines)+'\n')
    print(json.dumps(dict(group=g,clause_visits=len(ids),checkpoints=n,worlds=w,pairs=stats['pairs'],bytes=args.out.stat().st_size)))


if __name__=='__main__':main()
