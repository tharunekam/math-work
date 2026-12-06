"""Create theorem-identical cyclic certificates from the immutable cutoff-139 inputs."""
import hashlib,json,re,sys,zipfile
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parent
z=zipfile.ZipFile(root/'cutoff139.zip')
manifest=json.loads((root/'139check/worker/finite139/receipts/lean-source-manifest.json').read_bytes())['rows']
pins={r['module']:r['sha256'] for r in manifest}
sha=lambda b:hashlib.sha256(b).hexdigest()
for name in sys.argv[1:]:
 fn='sources/'+name+'.lean';orig=z.read(fn);assert sha(orig)==pins[name]
 source=orig.decode();first=source.index('private def ');end=source.rindex('end Fleet687.Exact139')
 prefix=source[:first];body=source[first:end];suffix=source[end:]
 blocks=[q for q in re.split(r'(?=^private def \w+_phase : Profile :=)',body,flags=re.M) if q]
 assert ''.join(blocks)==body
 def transformed(b):
  assert b.count(': BucketOK ')==1 and b.count('(leafOK_of_bucketOK _ _ _ ')==1
  m=re.search(r'_sites : Profile := \[(.*?)\]',b);pairs=[(int(n),int(w)) for n,w in re.findall(r'\((\d+),(\d+)\)',m[1])]
  bits=(sum(w for n,w in pairs)+1).bit_length();radix=1<<bits
  packed=sum(w<<(bits*n) for n,w in pairs)
  assert packed.bit_length()<=8280
  return b.replace(': BucketOK ',': Fleet687.PackedRows.cyclicOK '+str(radix)+' '+hex(packed)+' spec ').replace('(leafOK_of_bucketOK _ _ _ ','(Fleet687.PackedRows.leaf_of_cyclic _ _ _ ')
 out=prefix.replace('import Spec139','import Spec139\nimport CyclicCover')+''.join(map(transformed,blocks))+suffix
 public=re.findall(r'(?m)^theorem (\w+) : BlockedFromPrimes \[.*?\] :=',out)
 assert len(public)==len(blocks)
 for n in public:
  if '#print axioms Fleet687.Exact139.'+n+'\n' not in out:out+='\n#print axioms Fleet687.Exact139.'+n+'\n'
 dest=here/(name+'.lean');dest.write_text(out)
 result={'module':name,'input_sha256':sha(orig),'output_sha256':sha(out.encode()),'public':public,'radix':'1 << bit_length(sum(weights)+1)','encoding':'sum(w << (radix_bits * site))','exact_public_declarations':len(public),'changed':'Add CyclicCover, replace closed boolean and soundness bridge, retain every public theorem header and certificate declaration byte-for-byte.'}
 (here/(name+'.conversion.json')).write_text(json.dumps(result,indent=2)+'\n')
 print(name,len(orig),len(out.encode()),len(public))
