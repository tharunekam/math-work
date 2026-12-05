"""Make explicit kernel-checkable checkpoints for a cumulative single-seed Rule 30 count."""
from pathlib import Path
import sys
height=int(sys.argv[1]);width=int(sys.argv[2]);pagesize=int(sys.argv[3]);row=1;count=0
assert height%pagesize==0 and pagesize%width==0
for start in range(0,height,pagesize):
 previous='PackedCounts' if not start else 'CountBlock'+str(start)
 name='CountBlock'+str(start+pagesize)
 source=['prelude','import '+previous,'namespace Rule30Packed','set_option maxRecDepth 65536','set_option maxHeartbeats 0']
 if start==0: source.append('theorem countBlock0 : prefixState 0=(1,0) := rfl')
 for k in range(start,start+pagesize,width):
  old=row;before=count
  for t in range(k,k+width):
   count+=(row>>t)&1;row=(row<<2)^((row<<1)|row)
  source.extend([f'theorem countBlock{k+width} : prefixState {k+width}=(0x{row:x},{count}) :=', '  calc',f'    _ = advance {width} {k} 0x{old:x} {before} := advance_spec {width} {k} 0x{old:x} {before} countBlock{k}', '    _ = _ := rfl'])
 source.extend(['end Rule30Packed',f'#print axioms Rule30Packed.countBlock{start+pagesize}'])
 Path(name+'.lean').write_text('\n'.join(source)+'\n')
 print(name,count,flush=True)
