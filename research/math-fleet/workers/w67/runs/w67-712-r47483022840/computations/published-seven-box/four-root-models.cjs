'use strict';
const {tr,choose,range,pos}=require('./box.cjs');
const {statistics,direct}=require('./four-root-statistics.cjs');
const {counts}=require('./price-selected-moments.cjs');
function tuples(weights,k,visit){const a=[];function go(w){if(a.length===k){visit(a,w);return}
  for(let x=0;x<weights.length;x++){a.push(x);go(w*BigInt(weights[x]));a.pop()}}go(1n)}
function check(weights,shape){
  const n=weights.reduce((s,x)=>s+BigInt(x),0n),p=weights.length;
  const edge=(a,b,c)=>{let v=[a,b,c].sort((x,y)=>x-y);
    if(shape==='transversal')return new Set(v).size===3;
    if(shape==='four')return new Set(v).size===3&&v.join()!=='0,1,2';
    const z=Array(3).fill(0);for(const i of v)z[i]++;return z.every(t=>t===1)||z.some((k,i)=>k===2&&z[(i+1)%3]===1)};
  const degree=weights.map(()=>0n),links=weights.map(()=>weights.map(()=>0n));let edges=0n;
  for(let x=0;x<p;x++)for(let a=0;a<p;a++)for(let b=0;b<p;b++)if(edge(x,a,b)){
    links[x][a]+=BigInt(weights[b]);degree[x]+=BigInt(weights[a]*weights[b]);edges+=BigInt(weights[x]*weights[a]*weights[b]);
  }
  const cov=Array(7).fill(0n),actual=Array(7).fill(0n);
  tuples(weights,4,(v,w)=>{let j=0,d=0;for(const e of tr[4])if(edge(...e.map(i=>v[i]))){j++;if(e.includes(0))d++}
    if(j>=4)throw Error('non-free template');cov[j+d]+=w*(n*degree[v[0]]-edges)});
  const cached=new Map();let mass=0n,actualStats=[0n,0n,0n,0n,0n],assignments=0;
  tuples(weights,7,(v,w)=>{let m=0,e=0;for(const [i,t] of tr[7].entries())if(edge(...t.map(j=>v[j]))){m+=2**i;e++}
    if(!cached.has(m)){const a=[...statistics(m)],b=counts(m,e);b.push(e*(e-1)/2-b[2]-b[3]);
      if(cached.size%53===0&&a.join()!==direct(m).join())throw Error('literal root count');cached.set(m,[a,b])}
    const [a,b]=cached.get(m);for(let i=0;i<7;i++)actual[i]+=BigInt(a[i])*w;for(let j=0;j<5;j++)actualStats[j]+=BigInt(b[j])*w;mass+=w;assignments++;
  });
  if(mass!==n**7n||actual.some((a,i)=>a!==420n*cov[i]))throw Error('rooted covariance');
  let two=0n,five=0n,one=0n;
  for(let i=0;i<p;i++){one+=BigInt(weights[i])*degree[i]**2n;for(let j=0;j<p;j++){const w=BigInt(weights[i]*weights[j]);two+=w*links[i][j]**2n;five+=w*links[i][j]**5n}}
  const expected=[35n*edges*n**4n,21n*five,70n*edges**2n*n,315n*one*n**2n,210n*two*n**3n];
  if(actualStats.some((a,i)=>a!==expected[i]))throw Error('one of five motif normalizations failed');
  return {weights,shape,assignments,observed_graphs:cached.size,mass:String(mass),edge_numerator:String(edges),edge_denominator:String(n**3n),stationary:degree.every(d=>d*n===edges),rooted_totals:actual.map(String),motif_totals:actualStats.map(String)};
}
function verify(){const cases=[[[1,1,1],'cyclic'],[[2,3,5],'cyclic'],[[4,2,1],'cyclic'],[[1,1,1],'transversal'],[[1,2,3],'transversal'],[[1,1,1,1],'four'],[[2,3,5,7],'four']].map(([w,s])=>check(w,s));
  if(!cases.some(c=>c.stationary&&c.rooted_totals.every(v=>v==='0'))||!cases.some(c=>c.rooted_totals.some(v=>v!=='0')))throw Error('missing controls');
  return {assignments:cases.reduce((s,c)=>s+c.assignments,0),cases};
}
module.exports={check,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
