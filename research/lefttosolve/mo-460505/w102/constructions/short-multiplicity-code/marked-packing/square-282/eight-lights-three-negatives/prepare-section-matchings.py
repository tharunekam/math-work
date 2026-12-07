from pathlib import Path
import json,sys,zlib,base64,hashlib
p=sys.argv[1]
def get(fn):
 f=json.load(open(fn));b=zlib.decompress(base64.b64decode(f['zlib_base64']));assert hashlib.sha256(b).hexdigest()==f['sha256'];return json.loads(b)
inputs=get(p+'-six-flat-census.json');graphs=get(p+'-six-flat-heavy.json');L=json.load(open('templates-282.json'));who=[]
with open(p+'-matching-input.txt','w') as of:
 for s,graph in zip(inputs,graphs):
  B=L[s['layout']]['blocks'];core=s['core']
  for sub in graph['sections']:
   j=sub['index'];V=core+s['kept'][j];weights=s['weights']+[3]*(19-len(core));sat=[0,1,2,3]+[a for a in range(4,19) if weights[a]==3 and not any(a in b for b in B)]
   for k,edges in enumerate(sub['graphs']):
    i=len(who);who.append([s['layout'],s['mask'],*s['kernel'],j,k])
    print(i,*V,*(x for b in B for x in b),len(sat),*sat,len(edges),*(x for e in edges for x in e),file=of)
Path(p+'-matching-keys.json').write_text(json.dumps(who,separators=(',',':'))+'\n');print(len(who))
