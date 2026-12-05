from pathlib import Path
import re,json
from fast_tables import dec
raw=next(Path('../w138-split/package/proofs').glob('*H4.lean')).read_text()
s=next(Path('faster-leaves/proofs').glob('*H4.lean')).read_text()
out='prelude\nimport Init.Data.Array.Basic\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Tactics\nnamespace FCase\n'+dec
for base,group in [('lit',128),('reason',128),('pair',64)]:
 a=[int(x,0) for m in re.finditer(r'(?m)^def '+base+r'\d+ : Array Nat := #\[([^\n]*)\]',raw) for x in m[1].split(',')]
 ix=len(a)-1
 if base=='reason':ix=max(range(len(a)),key=lambda i:a[i].bit_length())
 k=ix//32;pg=k//4
 l=re.search(r'(?m)^def w'+base+str(pg)+r' : Array Nat := #\[[^\n]*\]',s)[0]
 out+=l+'\n' + f'theorem {base}Exact : fastValue (w{base}{pg}.getD {k%4} 0) 32 {ix%32} = {hex(a[ix])} := by decide +kernel\n#print axioms {base}Exact\n'
l=re.search(r'(?m)^def physicalCode [^\n]*',s)[0];out+=l+'\n'
v=[int(x,0) for x in re.search(r'(?m)^def physical : Array Nat := #\[([^\n]*)\]',raw)[1].split(',')]
out+=f'theorem physicalTail : physicalCode {len(v)-1} = {v[-1]} ∧ physicalCode {len(v)+2} = 0 := by decide +kernel\n#print axioms physicalTail\nend FCase\n'
Path('FastCaseReal.lean').write_text(out)
