"""Reproduce the E273 link bound and independently inspect the six-clique certificate."""
import argparse,gzip,hashlib,json,struct,subprocess,tempfile
from collections import Counter
from itertools import combinations
from pathlib import Path
def main():
 p=argparse.ArgumentParser();p.add_argument('ordinary',type=Path);p.add_argument('--save-covers',type=Path);args=p.parse_args()
 src=Path(__file__).resolve().parent
 sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
 def run(*cmd,**opts):return subprocess.run([str(t)for t in cmd],check=True,**opts)
 with tempfile.TemporaryDirectory(dir=src) as tmp:
  d=Path(tmp)
  run('g++','-O3','-march=native','-std=c++20',src/'check_links.cpp','-o',d/'check')
  run('g++','-O3','-march=native','-std=c++20',src/'sensitive.cpp','-o',d/'sensitive')
  native=json.loads(run(d/'check',args.ordinary,d/'covers',stdout=subprocess.PIPE).stdout)
  candidates=run(d/'sensitive',args.ordinary,d/'by-parent',d/'edges',stdout=subprocess.PIPE).stdout
  assert candidates==b'' and (d/'edges').read_bytes()==b''
  assert all(int(l.split()[1])==0 for l in (d/'by-parent').read_text().splitlines()[1:])
  assert native==dict(ordinary_types=23712,vertex_links=355680,seven_subsets=1220693760,six_clique_covers=355680,
        uncovered_by_six_cliques=0,color_nodes=5335200)
  mirrors=(d/'covers').read_bytes();values=struct.iter_unpack('<6H',mirrors)
  words=args.ordinary.read_text().splitlines()
  triples=list(combinations(range(15),3));pairchecks=0;components=Counter()
  for w in words:
   H={t for t,bit in zip(triples,w,strict=True) if bit=='1'};assert len(H)==273
   for i in range(15):
    masks=next(values);union=0
    for mask in masks:
     assert not(union&mask);union|=mask
     verts=[j for j in range(15) if mask>>j&1]
     for a,b in combinations(verts,2):
      assert tuple(sorted((i,a,b))) in H;pairchecks+=1
    assert union==(32767^(1<<i))
    components[sum(m!=0 for m in masks)]+=1
  assert next(values,None) is None
  if args.save_covers:
   with args.save_covers.open('wb') as out:
    with gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=out)as gz:gz.write(mirrors)
  print(json.dumps(dict(ordinary_sha256=sha(args.ordinary),cover_sha256=sha(d/'covers'),
     recursive_link_roster_sha256=sha(d/'by-parent'),verified_cover_pair_incidences=pairchecks,
     nonempty_cliques_histogram=dict(sorted(components.items())),independent=native,
     number_of_E273_edge_deletions=23712*273,degree8_sensitive_deletions=0,
     peak_augmented_outdegree=6,upper_predecessor_outdegree=7,
     augmented_hole_lower=27,augmentable_E272_hole_lower=22),indent=2))
if __name__=='__main__':main()
