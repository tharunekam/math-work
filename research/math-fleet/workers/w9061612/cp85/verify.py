"""Add exact six-site constraints to the W05 (3,4,6) rank verifier."""
from pathlib import Path
from collections import defaultdict
from itertools import product
import hashlib,importlib.util,json,sys

def imp(name,path,h=None):
 if h:assert hashlib.sha256(path.read_bytes()).hexdigest()==h
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

if __name__=='__main__':
 table,n,coord_path,audit_path,base_path,tern_path,flex_path=sys.argv[1:]
 n=int(n);coords=imp('coords',Path(coord_path))
 inp=Path(audit_path).read_bytes();assert hashlib.sha1(b'blob '+str(len(inp)).encode()+b'\x00'+inp).hexdigest()=='c45d375119571d8437c64384377a27fd10604e4f'
 audit=imp('audit',Path(audit_path));audit.coordinate_lengths=coords.coordinate_lengths
 base=imp('base',Path(base_path),'a7550a02cf6f7f329a2c6c0120f62688e0d3cd267ce8f6764fd9a367ebf19ebf')
 tern=imp('tern',Path(tern_path),'c6954048d238da02a3e0ed50aa3aa5d7afdc7049a7898a58b7bf5a9dd67091ee')
 flex=imp('flex',Path(flex_path),'147f01bd7f890bba620839afc70746d5877c6c6b3d936d305a049af5359143d6');flex.squared=tern.squared;flex.V=tern.V
 line=coords.rows(Path(table))[n-1];J,M,w,s=line;row={'J':J,'mask':M,'word':w,'ranks':s}
 groups=defaultdict(list)
 for key,form in coords.coordinate_lengths(J,M,w).items():groups[form].append(key)
 prior=coords.check(n,line,audit);extra=[];remaining=[]
 for ranks in prior['surviving_ranks']:
  try:cert=flex.anchor_check(row,groups,ranks,base)
  except AssertionError:cert=None
  if cert is None:remaining.append(ranks)
  else:extra.append({'ranks':ranks,'certificate':cert})
 print(json.dumps({'position':n,'marked':J,'mask':M,'word':w,'prior_check':prior,'six_anchor_exclusions':extra,'surviving_ranks':remaining,'excluded':not remaining},indent=2))
