import json
from pathlib import Path
P=Path(__file__).resolve().parent;B=P.parents[1]/'general/ratio2/twist7-certificate';s=(B/'replay.py').read_text();ns={};exec(s[s.index('class Group:'):s.index('def parse_rationals')],ns);d=json.loads((B/'final.json').read_text());(n,o,l,g,pts),=d['ternary_group'];G=ns['Group'](o,l);r=G.quotient(8);v=(2,0,1,6);ev=G.images(g,r,[v])[v];lm={tuple(k):r[h]for k,h in pts}
gr,rows=d['ternary_logs'];w=(2,0,1,7);lv=tuple(sum(a*(b[i]//3)for a,b in zip(w,gr))%9 for i in [0,1]);out=[(t,z,a,b)for (t,z),(a,b)in rows if a%3==0 and b%3==0 and lm[t%27,z%27]==ev and (a//3%9,b//3%9)==lv]
assert len(out)==3 and all(t%81==59 and z%81==42 for t,z,a,b in out)
print(json.dumps(out))
