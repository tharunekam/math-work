"""Encode each physical kernel by its explicit span generators and retain the full-coordinate SHA."""
import hashlib,struct,zlib,json,base64
from pathlib import Path
def project(inputs,columns):
 texts=[Path(n).read_bytes() for n in inputs];items=[]
 for buf in texts:
  for row in buf.splitlines():
   n=list(map(int,row.split()));items.append((n[:2],n[3:3+columns]))
 raw=b''.join(struct.pack('<BB'+'H'*columns,*labels,*kernel) for labels,kernel in items)
 return dict(records=len(items),shape='little-endian uint8 layout, uint8 signed mask, then '+str(columns)+' uint16 kernel basis vectors',raw_kernel_sha256=hashlib.sha256(raw).hexdigest(),zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),full_coordinate_streams=[dict(filename=n,bytes=len(t),sha256=hashlib.sha256(t).hexdigest()) for n,t in zip(inputs,texts)])
p=dict(original_dimension_9_rank7=project(['nine-rank7-positives.tsv'],2),standard_dimension_9_rank6=project([f'standard-r{s}-positive.tsv' for s in [5,7,8,9]],3))
Path('nine-kernel-rosters.json').write_text(json.dumps(p,separators=(',',':'))+'\n')
print([(k,v['records'],v['raw_kernel_sha256']) for k,v in p.items()])
