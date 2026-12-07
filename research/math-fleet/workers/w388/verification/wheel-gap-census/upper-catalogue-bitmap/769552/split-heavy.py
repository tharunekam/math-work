from pathlib import Path
import hashlib,json,re,sys
def split(s,module):
 manifest=s/'slices.json';m=json.loads(manifest.read_bytes())
 src=s/(module+'.lean');old=src.read_text()
 if module+'Part0' in m['order']:return
 assert hashlib.sha256(old.encode()).hexdigest()==m['sources'][src.name]
 starts=[x.start() for x in re.finditer(r'(?m)^private def rows\d+ : Rows',old)]
 last=old.index('private theorem combined');head=old[:starts[0]]
 ns=re.search(r'(?m)^namespace (\S+)',head)[1]
 sub=[]
 for i,p in enumerate(starts):
  block=old[p:(starts[i+1] if i+1<len(starts) else last)].replace('private theorem segment','theorem segment')
  decl=re.search(r'theorem (segment\d+)',block)[1];name=module+'Part'+str(i);f=s/(name+'.lean')
  f.write_text(head+block+'end '+ns+'\n#print axioms '+ns+'.'+decl+'\n');m['sources'][f.name]=hashlib.sha256(f.read_bytes()).hexdigest();sub.append(name)
 replacement=''.join('import '+n+'\n' for n in sub)+head[head.index('\nnamespace'):]+old[last:]
 src.write_text(replacement);m['sources'][src.name]=hashlib.sha256(src.read_bytes()).hexdigest()
 i=m['order'].index(module);m['order'][i:i]=sub
 m.setdefault('adaptive_splits',[]).append(dict(original_module=module,original_source_sha256=hashlib.sha256(old.encode()).hexdigest(),pieces=sub))
 manifest.write_text(json.dumps(m,indent=2)+'\n')
if __name__=='__main__':split(Path(sys.argv[1]),sys.argv[2])
