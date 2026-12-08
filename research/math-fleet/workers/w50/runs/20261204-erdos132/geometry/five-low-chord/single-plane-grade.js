'use strict';
function gradeSingleLowChord(chart) {
 if(chart.empty)return {empty:true,maximum:0};
 const {E,P,sites,edges,ban,circle}=chart,raw=sites.map((s,i)=>sites.slice(0,i).map((_,j)=>edges(i,j)));
 function graph(test) {
  const v=sites.map((s,i)=>test(s.rad)?i:-1).filter(i=>i>=0),adj=(i,j)=>((sites[i].w>>6)!==(sites[j].w>>6))&&raw[Math.max(i,j)][Math.min(i,j)].some(test);
  let n=0;function visit(s,choices){n=Math.max(n,s);for(let j=0;j<choices.length&&s+choices.length-j>n;j++)visit(s+1,choices.slice(j+1).filter(v=>adj(choices[j],v)));}
  visit(0,v);return 6+n;
 }
 const generic=graph(p=>!p.length);if(generic>=17)throw Error('generic large graph');
 const top=(v,d)=>E.zero(v[d]||E.O);
 const infinity=circle&&!ban.some(v=>top(v,2))?graph(v=>top(v,4)):0;
 const norm=P.normalize,key=p=>p.map(a=>a.join(',')).join('/'),supports=new Map();
 function save(x){
  let f=norm(x);if(f.length<2)return;f=P.quot(f,P.gcd(f,P.derivative(f)));
  for(const b of ban){if(f.length<2)return;const h=P.gcd(f,b);if(h.length>1)f=P.quot(f,h);}
  if(f.length>=2)supports.set(key(f),f);
 }
 sites.forEach(s=>save(s.rad));
 const all=sites.map((s,i)=>!s.rad.length?i:-1).filter(i=>i>=0);
 if(all.length+6>=17)for(const i of all)for(const j of all){if(j>=i||(sites[i].w>>6)===(sites[j].w>>6))continue;
  if(!raw[i][j].some(v=>!v.length))raw[i][j].forEach(save);
 }
 const done=new Map();let split=0,maximum=Math.max(generic,infinity);const large=[];
 function inspect(f) {
  const tag=key(f);if(done.has(tag))return done.get(tag);
  const memo=new Map();let factor;
  function test(v){if(!v.length)return true;if(v.length===1)return false;if(memo.has(v))return memo.get(v);
   const g=P.gcd(f,v);if(g.length>1&&g.length<f.length)factor=g;const hit=g.length>1;memo.set(v,hit);return hit;
  }
  let n=graph(test);
  if(n>=17&&factor){split++;n=Math.max(inspect(factor),inspect(P.quot(f,factor)));}
  else if(n>=17)large.push({support:tag,maximum:n});
  done.set(tag,n);return n;
 }
 for(const f of supports.values())maximum=Math.max(maximum,inspect(f));
 return {generic,infinity,supports:supports.size,graded:done.size,split,maximum,large};
}
module.exports={gradeSingleLowChord};