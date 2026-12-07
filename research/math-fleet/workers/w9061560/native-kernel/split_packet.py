"""Split an original Green proof packet at explicit branch positions and kernel-check its smaller subtrees."""
import argparse,hashlib,json,re,sys
from pathlib import Path
d=Path(__file__).resolve().parent;w=d.parent;sys.path.insert(0,str(w/'solver'))
from pack_fixture import parse,code
arg=argparse.ArgumentParser(description=__doc__);arg.add_argument('role',choices=['H1','H2','H3','H4']);arg.add_argument('--cap',type=int,default=4);p=arg.parse_args()
assert 1<=p.cap<=128
src=(d/(p.role+'Probe.lean')).read_text()
m=re.search(r'\(packet (\d+) (0x[0-9a-f]+) \((0x[0-9a-f]+), (0x[0-9a-f]+)\)\)',src);assert m
fuel,tape,r,b=(int(x,0) for x in m.groups())
def unpack_col(height,t):
 if not height:return bytes([255]),t
 if t&1:
  pos=(t>>1)&255;assert pos<218
  l,v=unpack_col(height-1,t>>9);rr,tail=unpack_col(height-1,v)
  return bytes([pos])+l+rr,tail
 return bytes([255]),t>>1
def unpack(n,t):
 assert n>0
 if t&1:
  pos=(t>>1)&255;assert pos<218
  l,v=unpack(n-1,t>>9);rr,tail=unpack(n-1,v)
  return bytes([pos])+l+rr,tail
 g=(t>>1)&7;height=(t>>4)&31;width=(t>>9)&2047;v=(t>>20)&((1<<width)-1)
 tree,left=unpack_col(height+1,v);assert left==0 and tree.count(255)<=1<<g
 return tree,t>>(20+width)
tree,tail=unpack(fuel,tape);assert tail==0;root=parse(tree)
ns='OMA.W315FirstRed'
prefix='P110'+p.role+'B'+str(p.cap)
bodies=[];lemmas=[]
def visit(node,red,blue,path):
 if node.size<=p.cap:
  i=len(bodies);name=prefix+'U'+str(i).zfill(3);theorem='closed_'+name
  g=(node.size-1).bit_length();c,width=code(node)
  s=f'''prelude
import FullChecker
namespace {ns}
set_option maxHeartbeats 0
set_option maxRecDepth 100000 in
theorem {theorem} : ClosedState 218 ({hex(red)}, {hex(blue)}) :=
  reject6_sound (g := {g}) (r0 := 4) (r1 := 2) (r2 := 2) (r3 := 2) (r4 := 2) (r5 := 2) (r6 := 7)
    (height := {node.height}) (code := {hex(c)}) (by decide) (by decide +kernel)
end {ns}
'''
  (d/(name+'.lean')).write_text(s);bodies.append(dict(module=name,leaves=node.size,positions=path,g=g,source_sha256=hashlib.sha256(s.encode()).hexdigest()))
  return theorem
 left=visit(node.left,red|1<<node.p,blue,path+[(node.p,'red')])
 right=visit(node.right,red,blue|1<<node.p,path+[(node.p,'blue')])
 return '(br '+str(node.p)+' '+left+' '+right+')'
expr=visit(root,r,b,[])
out='prelude\n'+'\n'.join('import '+x['module'] for x in bodies)+f'\nnamespace {ns}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ntheorem closed_{prefix} : ClosedState 218 ({hex(r)}, {hex(b)}) :=\n  '+expr+f'\n#print axioms closed_{prefix}\nend {ns}\n'
(d/(prefix+'.lean')).write_text(out)
rec=dict(role=p.role,original_source_probe_sha256=hashlib.sha256(src.encode()).hexdigest(),root_state=[hex(r),hex(b)],original_tape_hex=hex(tape),explicit_tree_sha256=hashlib.sha256(tree).hexdigest(),tree_leaves=root.size,tree_nodes=2*root.size-1,largest_new_block=p.cap,modules=bodies,case_root=prefix,case_sha256=hashlib.sha256(out.encode()).hexdigest())
(d/(prefix+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(prefix,root.size,len(bodies),max(x['leaves'] for x in bodies),flush=True)
