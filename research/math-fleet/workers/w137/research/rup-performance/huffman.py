"""Build an exhaustively checked direct decoder for the finite prefix code in a public source."""
from pathlib import Path
import sys,re,json,hashlib
orig,source,dest,report=map(Path,sys.argv[1:]);raw=orig.read_text();s=source.read_text();stats={}
for n in ['lit','reason']:
 ptn=re.compile(r'^def '+n+r'Cut : Array Nat := #\[([^\]]+)\]',re.M);c=ptn.search(raw)
 if not c:continue
 cuts=[int(x,0) for x in c[1].split(',')];offs=[int(x,0) for x in re.search(r'^def '+n+r'Offset : Array Nat := #\[([^\]]+)\]',raw,re.M)[1].split(',')];assert len(cuts)==len(offs) and cuts[-1]==1<<(len(cuts)-1)
 words=[int(x,0) for line in re.findall(r'^def '+n+r'Hi\d+ : Array Nat := #\[([^\]]+)\]',raw,re.M) for x in line.split(',')];width=int(re.search(r'def '+n+r'Symbol[^\n]*\n[^\n]+?>>> \((\d+) \*',raw)[1]);lowbase=int(re.search(r'def '+n+r'Prefix[^\n]*\n.*?\(h \* (\d+) \+ bits %',raw,re.S)[1]);low=lowbase.bit_length()-1;assert lowbase==1<<low
 def decode(bits):
  acc=0
  for k in range(1,len(cuts)):
   acc=2*acc+((bits>>(k-1))&1)
   if acc<cuts[k]:
    idx=acc-offs[k];hi=(words[idx//32]>>(width*(idx%32)))% (1<<width);return hi,k
  raise ValueError('incomplete table')
 tab=[decode(v) for v in range(cuts[-1])];lane=width+4;w=sum((16*hi+k)<<(j*lane) for j,(hi,k) in enumerate(tab))
 for v in range(1<<(len(cuts)-1+low)):
  hi,k=decode(v);e=(w>>((v%cuts[-1])*lane))%(1<<lane);d=e%16;assert (e//16*lowbase+(v>>d)%lowbase,v>>(d+low))==(hi*lowbase+(v>>k)%lowbase,v>>(k+low))
 rep=f'''def {n}Prefix (bits : Nat) : Nat × Nat :=
  let entry := (0x{w:x} >>> ({lane} * (bits % {cuts[-1]}))) % {1<<lane}
  let used := entry % 16
  let tail := bits >>> used
  ((entry >>> 4) * {lowbase} + tail % {lowbase}, tail >>> {low})
'''
 s=ptn.sub(lambda x:x[0],s);s=re.sub(r'^def '+n+r'Cut : Array Nat :=.*?(?=^def '+n+r'Tokens )',lambda _:rep,s,flags=re.S|re.M)
 s=re.sub(r'('+n+r'Prefix) \d+ 1 0 bits',r'\1 bits',s)
 s=re.sub(r'^def '+n+r'Hi\d+ : Array Nat := [^\n]*\n','',s,flags=re.M);s=re.sub(r'^private def '+n+r'HiBlock\d+ [^\n]*\n','',s,flags=re.M)
 s=re.sub(r'^def '+n+r'HiRead \([^\n]*\n(?:    [^\n]*\n|  [^\n]*\n)*','',s,flags=re.M)
 stats[n]={'table_entries':len(tab),'prefix_continuations_checked':1<<(len(cuts)-1+low),'low_width':low}
dest.write_text(s);result={'source':orig.name,'final_bytes':dest.stat().st_size,'sha256':hashlib.sha256(dest.read_bytes()).hexdigest(),'checks':stats};report.write_text(json.dumps(result,indent=2)+'\n');print(result)
