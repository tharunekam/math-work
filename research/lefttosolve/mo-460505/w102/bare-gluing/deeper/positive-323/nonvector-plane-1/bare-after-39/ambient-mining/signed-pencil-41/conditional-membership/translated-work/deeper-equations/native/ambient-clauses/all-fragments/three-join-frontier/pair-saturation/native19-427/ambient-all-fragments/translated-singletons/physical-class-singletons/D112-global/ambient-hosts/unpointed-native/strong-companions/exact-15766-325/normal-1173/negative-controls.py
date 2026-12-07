"""Reject corrupt renderings of the newly certified group-45 case 9277."""
import hashlib,json,subprocess,sys,tempfile
from pathlib import Path
p=Path(__file__).resolve().parent
inputs=[p.parents[2]/'restored-native-pilot/full-unpointed.txt',p.parents[1]/'native-new-short/constraints.txt',p.parents[1]/'native-new-short/signed-families.txt']
native=p.parent/'verified-15766/check-cover';node=p.parent/'verified-15766/check-preorder.mjs'
original=(p/'9277/full.bin').read_bytes()
assert len(original)==606293 and hashlib.sha256(original).hexdigest()=='5fc0e509f6fbc684dcc62b05c143f02ff0db2234e070fa0db6524b75c8e6ad7f'
expectations={'out_of_range':bytes([255]),'already_covered_group':bytes([6]),'premature_prefix':original[:2]}
rows=[]
with tempfile.TemporaryDirectory() as tmp:
 for tag,data in expectations.items():
    f=Path(tmp)/(tag+'.bin');f.write_bytes(data)
    cpp=subprocess.run([native,*inputs,f,'1572','9277'],capture_output=True,text=True)
    js=subprocess.run(['node',node,*inputs,f,'9277'],capture_output=True,text=True)
    assert cpp.returncode and js.returncode
    rows.append({'physical_original':9277,'mutation':tag,'changed_tape_hex':data.hex(),'cpp_rejected_with_code':cpp.returncode,'node_rejected_with_code':js.returncode,
                 'cpp_verdict':cpp.stderr.strip()[:235],'node_verdict':next(line for line in js.stderr.splitlines() if line.startswith('Error:'))})
print(json.dumps(rows,indent=2))
