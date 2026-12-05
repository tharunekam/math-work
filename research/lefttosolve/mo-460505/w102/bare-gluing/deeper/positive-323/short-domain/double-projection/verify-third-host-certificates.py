"""Independently check third-host physical assignments and their four capacity certificates."""
from argparse import ArgumentParser
from array import array
import base64, hashlib, importlib.util, json, subprocess, tempfile, zlib
from pathlib import Path
HERE=Path(__file__).resolve().parent
def module(stem):
 s=importlib.util.spec_from_file_location(stem,HERE/(stem+'.py'));m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
geo=module('enumerate-third-host');screen=module('replay-row-projection')
p=ArgumentParser()
for k in ('short_domain','prepared','geometry45','flags','templates','row','host_census','witnesses','verifier'):p.add_argument(k,type=Path)
a=p.parse_args();row=json.loads(a.row.read_bytes());census=json.loads(a.host_census.read_bytes());witnesses=json.loads(a.witnesses.read_bytes())
assert census['signed_row']==row['row'] and census['two_host_case']==row['case']
d,s=census['forced_new_line'];assert [d,s] in row['required_lines']
flags=a.flags.read_bytes();assert hashlib.sha256(flags).hexdigest()==row['physical_sha256']
k=row['case']['prior'];_,_,T,hosts=screen.build_state(a.prepared,a.geometry45,row['case'])
for direction,total in row['required_lines']:
 for ax in {direction,geo.rep(geo.add(direction,total)),geo.rep(geo.sub(direction,total))}:
  assert T[ax] in (-1,total);T[ax]=T[geo.neg[ax]]=total
raw=a.templates.read_bytes();assert hashlib.sha256(raw).hexdigest()=='e3b6ca70448aef7be26237a011914ba08834230fbc91d1d00d3765dc2b24cee4'
old=json.loads((a.short_domain/f'signed1834-{k}-full-45-mask.json').read_bytes());mask=geo.decode(old['bitmask_zlib_base64']);assert hashlib.sha256(mask).hexdigest()==old['bitmask_sha256']
horn=next(m['mask'] for m in json.loads((a.short_domain/'signed1834-saturated-affine-horn.json').read_bytes())['models']if m['template']==k)
h=geo.decode(horn['z']);assert hashlib.sha256(h).hexdigest()==horn['sha']
with tempfile.TemporaryDirectory() as td:
 td=Path(td);(td/'signed').write_bytes(T.tobytes());(td/'mask').write_bytes(bytes(x|y for x,y in zip(mask,h)))
 (td/'second').write_text(''.join(f'{u} {v}\n'for u,v in row['case']['table']))
 out=subprocess.run([a.verifier,td/'signed',td/'mask',a.flags,a.templates,a.prepared/f'first-{k}.tsv',td/'second',str(d),str(s)],capture_output=True,text=True,check=True).stdout.splitlines()
 physical=set()
 for line in out[:-1]:
  q=line.split();assert q[0]=='model' and len(q)==27;values=list(map(int,q[1:]));physical.add(tuple(zip(values[::2],values[1::2])))
 assert out[-1]==f'summary 121 {len(physical)}'
local=[i for i in range(1,27)if i==geo.rep(i)]
expected={}
for H in census['survivors']:
 points=geo.plane(H['basis'])
 for j in H['templates']:
  cells=sorted((geo.rep(points[u]),points[raw[j*13+i]])for i,u in enumerate(local))
  expected[(tuple(H['basis']),j)]=cells
assert len(expected)==len(physical) and {tuple(x)for x in expected.values()}==physical
by_id={(tuple(q['basis']),q['template']):q for q in witnesses}
assert set(by_id)==set(expected)
joins=0
for key,q in by_id.items():
 cells=expected[key];assert sorted(map(tuple,q['cells']))==cells
 S=array('h',T);newhost={0}
 for ax,t in cells:
  assert S[ax] in (-1,t);S[ax]=S[geo.neg[ax]]=t;newhost.update((ax,geo.neg[ax]))
 assert len(newhost)==27 and all(geo.add(x,y)in newhost for x in newhost for y in newhost)
 w=q['witness'];assert w['reason']=='capacity' and len(set(w['points']))>=25
 ax,t=w['pencil'];L=w['line'];assert S[ax]==t and L==[0,ax,geo.sub(t,ax)] and len(set(L))==3
 events=[[e[0],e[1],[e[2],*e[3:]]]for e in w['events']]
 for y in w['points']:
  assert y not in L
  screen.core.replay_component(L,S,[*hosts,newhost],flags,{'shared_component':[w['points'][0],y],'events':events})
 joins+=len(events)
print(json.dumps(dict(row=row['row'],alternative_physical_bases=121,distinct_signed_third_hosts=len(physical),overfull=len(witnesses),primitive_joins=joins)))
