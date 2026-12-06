from pathlib import Path
import argparse,hashlib,json
import render
parser=argparse.ArgumentParser()
parser.add_argument('lower',type=Path)
parser.add_argument('output',type=Path)
a=parser.parse_args();root=Path(__file__).resolve().parent
modules=render.render(root,a.lower)
a.output.mkdir(parents=True,exist_ok=True)
digests={}
for name,content in modules.items():
    data=content.encode()
    (a.output/(name+'.lean')).write_bytes(data)
    digests[name]=hashlib.sha256(data).hexdigest()
(a.output/'sha256.json').write_text(json.dumps(digests,indent=2)+'\n')
print(len(modules),'modules,',sum((a.output/(m+'.lean')).stat().st_size for m in modules),'source bytes')
