"""Independently prove each scalar or original native ID from signed paths and original memberships."""
import argparse,base64,collections,hashlib,json,struct,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def read(p):return json.loads(p.read_bytes())
def dec(s):return zlib.decompress(base64.b64decode(s))
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ('geometry','bank','out'):p.add_argument(n,type=Path)
 a=p.parse_args();hs=a.geometry/'host-supply';st=hs/'global-short';src=st/'short-companions';claim=read(src/'projection.json');stage=read(st/'native-first12.json')
 assert claim['baseline_signed_sha256']==stage['bitmask_sha256']
 geo=SourceFileLoader('geom',str(a.geometry/'project-boundary.py')).load_module();known=geo.signed_families(map(lambda l:map(int,l.split()),(a.geometry/'known.tsv').read_bytes().splitlines()))
 edge=collections.defaultdict(set);wanted=set()
 objs={**{'s'+k:v for k,v in claim['signed_roots_ruled_out'].items()},**{'n'+k:v for k,v in claim['native_rows_ruled_out'].items()}}
 for v in objs.values():
  for path in v['paths']:wanted.update(zip(path,path[1:]))
 supportdata={}
 for name,path in [('new host',st/'host-supply/single-space-implications.json'),('old host',hs/'exact/single-space-implications.json')]:
  j=read(path);d=dec(j['signed_rooted_tables_zlib_base64']);assert digest(d)==j['signed_rooted_tables_sha256'];relevant={x for x,y in wanted}
  for line in d.splitlines():
   x,count,remaining=line.split(maxsplit=2);x=int(x)
   if x not in relevant:continue
   ls=list(map(int,remaining.split()));sp=ls[:13];sz=ls[13];commons=ls[14:14+sz];assert x in commons
   for y in commons:
    if (x,y) in wanted:edge[x,y].add(name);supportdata.setdefault((x,y),[sp,int(count)])
 for name,f,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
  j=read(a.geometry/(name+'.json'));b=base64.b64decode(j[f]);assert digest(b)==j['raw_sha256']
  for r in struct.iter_unpack(fmt,b):
   ys=[r[1]] if name=='wing-long' else [N*x for x in r[6:10]]
   for y in ys:
    if (r[0],y) in wanted:edge[r[0],y].add(name)
 for x,ys in read(st/'translated-intersections.json')['additional_implications_for_unexcluded_shorts'].items():
  for y in ys:edge[int(x),y].add('translated incidence')
 assert all(edge[e] for e in wanted)
 raw=a.bank.read_bytes();assert digest(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 model={m*8192+i:geo.signed_families(zip(c[::2],c[1::2])) for m,i,*c in struct.iter_unpack('<BH26H',raw) if 'n'+str(m*8192+i) in objs}
 S=dec(read(st/'all-positive-23839.json')['positive_sites_zlib_base64']);aug={int(k):set(a) for k,a in json.loads(S).items()}
 f=(a.geometry/'physical-1352-saturated.u8').read_bytes();assert digest(f)=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9'
 details={}
 for obj,v in objs.items():
  m=v['mark'];x,y,z=v['points'];s,partner=v['cause'];d,t=divmod(partner,N)
  assert m*N+x in aug[s] and (f[m*N+y]==1 or m*N+y in aug[s]) and f[m*N+z]==2
  assert len({x,y,z})==3 and geo.add(x,geo.add(y,z))==t
  assert d==min(geo.rep[geo.add(u,geo.neg[v])] for u,v in ((x,y),(x,z),(y,z)))
  starts=({int(obj[1:])} if obj[0]=='s' else model[int(obj[1:])])|known
  assert len(v['paths'])==2
  for path,required in zip(v['paths'],(s,partner)):
   assert path[0] in starts and path[-1]==required and all(edge[x,y] for x,y in zip(path,path[1:]))
  details[obj]=v
 out=dict(condition='Native7#1352',scalar_count=len(claim['signed_roots_ruled_out']),individually_refuted_models=len(model),distinct_positive_edges_used=len(wanted),positive_edge_sources=[[x,y,sorted(edge[x,y]),supportdata.get((x,y))] for x,y in sorted(wanted)],all_signed_physical_witnesses=details)
 a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(out['scalar_count'],len(model),len(wanted))
if __name__=='__main__':main()
