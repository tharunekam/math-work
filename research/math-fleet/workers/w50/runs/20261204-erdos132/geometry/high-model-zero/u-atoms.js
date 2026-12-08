'use strict';
function modelZeroAtoms(rows,F){
  const cs=[[2n],[0n,1n]],key=p=>p.join(',');
  function trace(s){const p=s.split(',').map(BigInt),n=(p.length-1)/2;if(!Number.isInteger(n)||p.some((c,i)=>p.at(-i-1)!==c))throw Error('reciprocal angular support required');while(cs.length<=n)cs.push(F.sub(F.shift(cs.at(-1),1),cs.at(-2)));let v=[p[n]];for(let k=1;k<=n;k++)v=F.add(v,cs[k].map(c=>c*p[n+k]));return F.prim(v);}
  const polys=new Map();for(const r of rows)for(const p of r.polys||[])if(!polys.has(p))polys.set(p,trace(p));
  const pieces=[];for(const p of polys.values()){let f=p;for(let i=0;i<pieces.length&&f.length>1;i++){const g=pieces[i],d=F.gcd(f,g);if(d.length<2)continue;f=F.quo(f,d);if(d.length!==g.length){pieces[i]=d;pieces.push(F.quo(g,d));}}if(f.length>1)pieces.push(f);}
  const wild=rows.filter(r=>r.polys===null).map(r=>[r.i,r.j,r.k]);
  function max(rows){return rows.filter(([i,j,k])=>i!==j||j!==k).length+Number(rows.some(([i,j,k])=>i===j&&j===k));}
  const atoms=pieces.map(f=>{const supporting=new Set([...polys].filter(([s,p])=>F.gcd(p,f).length===f.length).map(([s])=>s));const triples=rows.filter(r=>r.polys===null||r.polys.some(s=>supporting.has(s))).map(r=>[r.i,r.j,r.k]);return {f:key(f),upper:max(triples),triples};}).sort((l,r)=>l.f.localeCompare(r.f,'en'));
  if(rows.length!==512||max(wild)>10)throw Error('generic sector failed');
  return {wild,generic:max(wild),atoms};
}
module.exports={modelZeroAtoms};
if(require.main===module){const F=require('../verify_eight_seven_chords.js').integerPolynomials(),rows=Array.from({length:32},(_,i)=>require('./rows/u-'+i+'.json').rows).flat();console.log(JSON.stringify(modelZeroAtoms(rows,F),null,2));}
