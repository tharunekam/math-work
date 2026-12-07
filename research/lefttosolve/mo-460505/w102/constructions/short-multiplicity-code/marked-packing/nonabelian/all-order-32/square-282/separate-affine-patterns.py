"""Regenerate each omission pattern and check it separately using the fixed-family matcher."""
import hashlib,json,os,runpy,subprocess,tempfile
from pathlib import Path
def sections():
 lib=runpy.run_path('quotient-sections.py');sym=lib['actions']();unique={}
 for s in Path('checked-first-45-sections.tsv').read_text().splitlines()+Path('affine-input-final.tsv').read_text().splitlines():
  key=json.dumps(lib['normalize'](s,sym),separators=(',',':')).encode();unique.setdefault(hashlib.sha256(key).hexdigest(),s)
 return sorted(unique.items())
def main():
 cols=[];keys=[];prep=runpy.run_path('first-exterior-input.py')['prep']
 for d,row in sections():
  corp=prep(row)
  for i,pat in enumerate(corp['patterns']):
   e=pat['family'];sat=pat['always_external'];full=pat['full_match']
   cols.append([len(cols),*corp['marks'],*(j for q in corp['planes']for j in q),len(e),*(j for q in e for j in q),len(sat),*sat,len(full),*full]);keys.append([d,i,pat['omissions']])
 assert len(set(k[0]for k in keys))==16
 Path('separate-affine-patterns.json').write_text(json.dumps(keys,separators=(',',':'))+'\n')
 with tempfile.TemporaryDirectory()as td:
  exe=Path(td)/'match';subprocess.run(['c++','-std=c++17','-O3','affine-strong.cpp','-o',str(exe)],check=True)
  with open('separate-affine-patterns.log','w')as out:
   for col in cols:
    data=subprocess.run([str(exe)],input=(' '.join(map(str,col))+'\n').encode(),stdout=subprocess.PIPE,check=True).stdout.decode()
    assert data.startswith(str(col[0])+' ')and data.endswith(' found 0\n'),data
    out.write(data);out.flush()
 print('PASS',len(cols),'separately regenerated matching problems in 16 section orbits.')
if __name__=='__main__':main()
