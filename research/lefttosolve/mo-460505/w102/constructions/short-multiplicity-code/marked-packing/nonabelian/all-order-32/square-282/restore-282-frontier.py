"""Extract an immutable journal bundle into a new directory and verify every content hash."""
import argparse,base64,hashlib,json,lzma
from pathlib import Path
def main():
 p=argparse.ArgumentParser();p.add_argument('index',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
 entries=json.loads(a.index.read_text());pack=lzma.decompress(base64.b64decode(a.index.with_suffix('.xz.b64').read_bytes()));end=0
 a.output.mkdir(parents=True,exist_ok=False)
 for e in entries:
  name=Path(e['path'])
  assert not name.is_absolute()and '..'not in name.parts
  piece=pack[end:end+e['bytes']];end+=len(piece)
  assert len(piece)==e['bytes']and hashlib.sha256(piece).hexdigest()==e['sha256']
  f=a.output/name;f.parent.mkdir(parents=True,exist_ok=True)
  with f.open('xb')as out:out.write(piece)
 assert end==len(pack);print('PASS',len(entries),'journal files,',end,'bytes')
if __name__=='__main__':main()
