"""Rebuild compact field data, the 729 covers, and every bounded chart in a clean temporary directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,run,PIPE
import os,sys
from hashlib import sha256
h=Path(__file__).resolve().parent
gps=['perp_nine_field','perp_nine_norms','perp_nine_wild','perp_nine_global','perp_nine_local','perp_nine_control']
pys=['perp_nine_filter','perp_nine_wild_filter','perp_nine_global_local','perp_nine_charts','perp_nine_lift']
with TemporaryDirectory() as tmp:
 base=Path(tmp);w=base/'w14_constructive/rank11';w.mkdir(parents=True);(base/'elliptic').symlink_to(h.parent.parent/'elliptic')
 gp=base/'elliptic/runtime/usr/bin/gp';options=[str(gp),'-fq','-s','600000000']
 for s in gps:(w/(s+'.gp')).write_text((h/(s+'.gp')).read_text().replace('/tmp/w14_',str(base)+'/w14_'))
 for s in pys:(w/(s+'.py')).write_bytes((h/(s+'.py')).read_bytes())
 def g(s):
  r=run([*options,s+'.gp'],cwd=w,capture_output=True,check=True)
  if r.stderr:raise RuntimeError(r.stderr.decode())
  (w/(s+'.log')).write_bytes(r.stdout)
 def p(s,name=None):
  r=run([sys.executable,s+'.py'],cwd=w,capture_output=True,check=True)
  if r.stderr:raise RuntimeError(r.stderr.decode())
  if name:(w/name).write_bytes(r.stdout)
 def same(s):
  f=w/s;q=h/s
  if f.read_bytes()!=q.read_bytes():raise AssertionError('different receipt '+s)
  print('reproduced',s,sha256(f.read_bytes()).hexdigest(),flush=True)
 g(gps[0]);g(gps[1]);p(pys[0],'perp_nine_filter.log');g(gps[2]);p(pys[1],'perp_nine_wild_filter.log');g(gps[3]);p(pys[2],'perp_nine_global_local.summary');p(pys[3])
 for s in ['perp_nine_filter.log','perp_nine_wild_filter.log','perp_nine_global.log','perp_nine_global_local.summary','perp_nine_global_local.log']:same(s)
 run(['g++','-O3','-std=c++17',str(h/'perp_nine_scan.cpp'),'-o',str(base/'scan')],check=True)
 g('perp_nine_control')
 s=next(l[5:] for l in (w/'perp_nine_control.log').read_bytes().splitlines() if l.startswith(b'SCAN '))+b'\n'
 cont=run([str(base/'scan'),'13'],input=s,capture_output=True,check=True);(w/'perp_nine_control.out').write_bytes(cont.stdout);same('perp_nine_control.out')
 with (w/'perp_nine_charts.err').open('wb') as ge,(w/'perp_nine_scan.log').open('wb') as e,(w/'perp_nine_scan.out').open('wb') as o:
  a=Popen([*options,'perp_nine_charts.gp'],cwd=w,stdout=PIPE,stderr=ge)
  b=run([str(base/'scan'),'13'],stdin=a.stdout,stdout=o,stderr=e,check=True)
  a.stdout.close();assert a.wait()==0
 assert not (w/'perp_nine_charts.err').read_bytes()
 same('perp_nine_scan.log');same('perp_nine_scan.out');p('perp_nine_lift')
