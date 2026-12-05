import re,urllib.request,json,hashlib
from html import unescape
from concurrent.futures import ThreadPoolExecutor
live='http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign.html'
historical='https://web.archive.org/web/20071105182220id_/http://abel.math.umu.se:80/~klasm/Data/hypergraphs/coveringdesign.html'
def check(u):
 with urllib.request.urlopen(u,timeout=40) as f:b=f.read()
 s=b.decode('latin1');out={}
 for m in re.finditer(r'(?is)N\s*=\s*(\d+)\s*</[^>]+>.*?<table[^>]*>(.*?)</table>',s):
  n=int(m.group(1));grid=[]
  for row in re.findall(r'(?is)<tr[^>]*>(.*?)</tr>',m.group(2)):
   cells=[unescape(re.sub(r'<[^>]*>','',x)).strip() for x in re.findall(r'(?is)<t[dh][^>]*>(.*?)</t[dh]>',row)]
   if cells:grid.append(cells)
  k=n-3;t=n-4
  if str(t) not in grid[0]:continue
  col=grid[0].index(str(t));entry=next(r for r in grid[1:] if r[0]==str(k))[col]
  out[n]={'k':k,'t':t,'printed':entry}
 assert out[13]['printed']=='112, 138' and out[14]['printed']=='144, 286' and out[15]['printed']=='180, 8'
 return {'url':u,'length':len(b),'sha256':hashlib.sha256(b).hexdigest(),'table_entries':out}
with ThreadPoolExecutor() as ex:
 print(json.dumps(list(ex.map(check,(live,historical))),sort_keys=True))
