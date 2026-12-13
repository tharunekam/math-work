import json
r=[]
for f in ('results.json','line-results.json'):
 for d in json.load(open(f)):
  a=[d.get('pool',d.get('case')),d['kind'],d.get('layout',''),int(d.get('shift',False)),d['n'],d['K'],d['P'],d['R2'],d['gcd']]
  for t in d['totals']:a.append([t[k] for k in ['T','secant_pairs','max_fiber','max_bisector','nontrivial_Q','multi_pin_pairs','multi_pin_Q','checks','sharp_span','weights']])
  a.append([d.get('A_line',0),d.get('B_line',0),d.get('B_opposite_pairs',0),d.get('line_certificates',0)])
  r.append(a)
with open('python-summary.json','w') as f:json.dump(r,f,separators=(',',':'));f.write('\n')
for x in r: print(json.dumps(x,separators=(',',':')))
