"""Replay the 406-edge extension search and both balanced cyclic lower constructions."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import gzip
import sys

HERE=Path(__file__).resolve().parent


def unpack(packed):
    data=gzip.decompress(packed.read_bytes())
    assert len(data)==958*70
    words=[''.join(str(data[70*j+i//8]>>(i%8)&1) for i in range(560)) for j in range(958)]
    assert len(set(words))==958 and all(s.count('1')==335 for s in words)
    triples=list(combinations(range(16),3))
    index={t:i for i,t in enumerate(triples)}
    quads=[[index[t] for t in combinations(q,3)] for q in combinations(range(16),4)]
    assert all(any(w[i]=='0' for i in q) for w in words for q in quads)
    return words


def witness(part_sizes, edge_count):
    parts=tuple(i for i, size in enumerate(part_sizes) for _ in range(size))
    edges=set()
    for t in combinations(range(len(parts)),3):
        c=[parts[i] for i in t]
        if len(set(c))==3 or any(c.count(a)==2 and c.count((a+1)%3)==1 for a in range(3)):
            edges.add(t)
    quads=tuple(combinations(range(len(parts)),4))
    assert len(edges)==edge_count and all(any(t not in edges for t in combinations(q,3)) for q in quads)
    return len(edges),len(quads)


def main():
    path=Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'markstrom-335.gz'
    words=unpack(path)
    assert (17*335)//14==406 and (14*406+16)//17==335
    for parts, target in [((6,6,5),405),((6,6,6),486)]:
        print('Cyclic construction, vertices, edges and checked quadruples:',sum(parts),*witness(parts,target),flush=True)
    assert (18*405)//15==486
    with TemporaryDirectory() as temp:
        temp=Path(temp)
        parents=temp/'parents.txt'
        parents.write_text('\n'.join(words)+'\n')
        run(['cc','-O3','-std=c11',str(HERE/'enumerate.c'),str(HERE/'emit.c'),'-o',str(temp/'grow')],check=True)
        check=run([str(temp/'grow'),'16','406','30000000000',str(parents),'/dev/null',str(temp/'children.txt')],
                  capture_output=True,text=True,check=True)
        print(check.stdout,end='')
        print(check.stderr,end='')
        assert check.stdout.strip()=='n=17 target=406 parents=958 nodes=22173769 pruned=5751985 links=0 complete=1'
        assert (temp/'children.txt').read_bytes()==b''
        print('Sixteen-point roster SHA-256:',sha256(parents.read_bytes()).hexdigest())
    print('Ordinary maxima at seventeen and eighteen vertices: 405, 486.')
    assert (17*757+810)//15==911
    assert 3*909*9<=5*17**3<3*910*9
    print('Mixed seventeen-colour score upper bound from sixteen-colour 757: 911.')


if __name__=='__main__':
    main()
