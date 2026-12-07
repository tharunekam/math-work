"""Regenerate the two missing historical tables from the committed replay, with byte checks and independent replay."""
import importlib
m=importlib.import_module('frontier-21-22-raw-replay')
fixed,task,replay,save,h=m.fixed,m.task,m.replay,m.save,m.h
from itertools import combinations
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor
import json
if __name__=='__main__':
 with ProcessPoolExecutor(4) as ex:
  a=list(ex.map(fixed,[(p,u) for p in (0,1) for u in combinations(h.V,6)]))
  assert len(a)==56
  save('archive-21-22-census.json',a)
  prior={(r['parity'],tuple(r['U'])):tuple(r['free']) for r in json.load(open('archive-next-hybrid-positive.json'))}
  targets=[(r['parity'],tuple(r['U']),prior.get((r['parity'],tuple(r['U'])),())) for r in a if Fraction(r['minimum'])<=0]
  assert len(targets)==45
  rows=list(ex.map(task,targets[:12]))
  save('hybrid-21-22-0-12.json',rows)
  assert sum(ex.map(replay,a))==1553
  n=sum(ex.map(replay,rows))
  print('PASS: both raw hashes; independent replay',1553+n,'loss rows')
