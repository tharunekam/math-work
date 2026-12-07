from pathlib import Path
import hashlib,zlib,base64,itertools,json,runpy
p=Path(__file__).parent
func=runpy.run_path(str(p/'verify-original-native-carriers.py'))
def read(name):return json.loads((p/(name+'.json')).read_bytes())
def bitdoc(d,field):return bytearray(zlib.decompress(base64.b64decode(d[field])))
def sha(d):return hashlib.sha256(d).hexdigest()
def indices(d):
 return {(s,i) for s in range(36) for i in range(1,8192) if d[(8192*s+i)//8]&(1<<(i%8))}
def banned(mask,k):return bool(mask[k//8]&(1<<(k%8)))
def add(mask,k):
 d,t=divmod(k,2187)
 axes=set(func['arms'](d,t))
 assert len(axes)==(3 if t else 1) and min(axes)==d
 for a in axes:
  j=2187*a+t;mask[j//8]|=1<<(j%8)
 return sorted(axes)
def exact_native():
 base=read('original-native-59493')
 mask=bitdoc(base,'native_zlib_base64');assert sha(mask)==base['native_sha256']
 alive=indices(mask);assert len(alive)==59493
 return alive,func['read_bank'](read('inputs/bank'),alive)
def main():
 alive,rows=exact_native()
 neg=[set(o['assumptions']) for o in read('bare-next-six')['obstructions']]
 removed=[[m,i,sorted(t)] for m,i in sorted(alive) for t in neg if t<=rows[m,i]]
 result={'unconditional_native_baseline':'dd31776529c54b235f3d7d9ad35bd179bae0b5e8','tested':len(rows),'clauses':[sorted(t) for t in neg],'original_rows_eliminated':removed,'remaining':len(alive)-len({(m,i) for m,i,t in removed})}
 (p/'native-next-six.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(result)
if __name__=='__main__':main()

