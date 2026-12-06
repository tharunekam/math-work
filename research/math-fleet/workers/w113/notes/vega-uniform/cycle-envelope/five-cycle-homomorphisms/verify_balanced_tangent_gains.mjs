import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function sharpTangent(rows,registry) {
  const vertices=[...Array(13).keys()],has=(m,i)=>Boolean(m&(1<<i)),members=m=>vertices.filter(x=>has(m,x));
  const ks=[0,1,2,3,4],templates=[];
  for(const i of ks)for(const j of ks.filter(v=>v>i&&(v-i)===2||v>i&&(v-i)===3))for(const p of ks.filter(v=>v!==i&&v!==j)){
    const d=ks.map(k=>k===p?1:k===i||k===j?2:0);
    if(ks.reduce((s,k)=>s+d[k]*d[(k+1)%5],0)===2)templates.push(d);
  }
  if(templates.length!==10)throw Error('templates');
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const det=A=>{if(!A.length)return 1;if(A.length===1)return A[0][0];return A[0].reduce((s,e,k)=>s+e*(k%2?-1:1)*det(A.slice(1).map(r=>r.filter((_,j)=>j!==k))),0)};
  function solve(row,ambient) {
    const groups=row.classes.map(members),free=groups.flatMap(v=>v.slice(0,-1)),d=free.length;
    if(d>3)throw Error('unexpected dimension');
    const ix=new Map(free.map((v,k)=>[v,k])),zero=()=>Array(d+1).fill(0),poly=Array.from({length:13},zero),facets=[];
    for(const a of groups){const last=a.at(-1);poly[last][0]=1;
      for(const v of a.slice(0,-1)){poly[v][1+ix.get(v)]=1;poly[last][1+ix.get(v)]=-1}
      for(const v of a)facets.push(poly[v]);}
    const locals=members(ambient),terms=[];
    const originalNeighbors=(v,k)=>{const b=zero();b[0]=2;for(let h=0;h<5;h++)for(const u of groups[h])if(has(rows[v],u))
      for(let l=0;l<=d;l++)b[l]-=k[h]*poly[u][l];return b;};
    for(const v of locals)for(const k of templates)terms.push(originalNeighbors(v,k));
    const planes=new Map;
    for(const a of [...facets,...terms]){
      if(!a.slice(1).some(Boolean))continue;
      const den=a.reduce(gcd,0),sign=a.find(Boolean)>0?1:-1;
      const b=a.map(x=>sign*x/den);planes.set(b.join(','),b);
    }
    const hypers=[...planes.values()],apply=(a,x)=>a.reduce((s,v,i)=>s+v*x[i],0);
    let best=null,valid=0;const points=new Set;
    function evalPt(chosen){
      const n=chosen.map(a=>a.slice(1)),ds=det(n);if(!ds)return;
      const x=[ds,...free.map((_,j)=>det(n.map((r,i)=>r.map((v,k)=>k===j?-chosen[i][0]:v))))].map(v=>ds<0?-v:v);
      const g=x.reduce(gcd,0),pt=x.map(v=>v/g),sig=pt.join(',');if(points.has(sig))return;points.add(sig);
      if(!facets.every(a=>apply(a,pt)>=0))return;valid++;
      const value=terms.reduce((s,a)=>s+Math.max(0,apply(a,pt)),0)-6*locals.length*pt[0];
      const frac=[value,pt[0]],factor=gcd(...frac);for(let l=0;l<2;l++)frac[l]/=factor;
      if(!best||frac[0]*best[1]<best[0]*frac[1])best=[...frac,pt];
    }
    function enumerate(chosen,pos){if(chosen.length===d){evalPt(chosen);return}for(let i=pos;i<hypers.length;i++)enumerate([...chosen,hypers[i]],i+1)}
    enumerate([],0);if(!best)throw Error('no vertices');
    return {support:row.support,classes:row.classes,variables:free,hyperplanes:hypers.length,vertices:valid,minimum:best.slice(0,2),attaining:best[2]};
  }
  const graphs={};
  for(const mask of [8191,2037,2041]){
    const elig=registry.cert.filter(x=>(x.support&mask)===x.support);
    const max=elig.filter(x=>!elig.some(y=>x!==y&&(x.support&y.support)===x.support));
    const r=max.map(row=>solve(row,mask));
    let m=r[0].minimum;
    for(const row of r){const val=row.minimum;if(val[0]*m[1]<m[0]*val[1])m=val}
    graphs[mask]={allProducts:elig.length,maximalProducts:r.length,minimum:m,extremalMaximalSupports:r.filter(x=>x.minimum[0]*m[1]===m[0]*x.minimum[1]).map(x=>x.support),detail:r};
  }
  return {units:'one hundredth of unordered energy per unit minimum coordinate',graphs};
}
const get=n=>readFileSync(new URL(n,import.meta.url),'utf8'),sha=t=>createHash('sha256').update(t).digest('hex');
const guard=get('../../../c00-sharpness/C00PrimitiveGuard.lean'),blob=get('../three-pentagon-halves/cyclic-fibres.json');
if(sha(guard)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||sha(blob)!=='5614a658303066b712cbd7391fa018cc8da286fca1bc1183c08b12a07b2af4d9')throw Error('original source authentication');
const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{if(+m[1]!==i)throw Error('row');return +m[2]});
console.log(JSON.stringify({originalGraphSHA256:sha(guard),originalFibresSHA256:sha(blob),...sharpTangent(rows,JSON.parse(blob))},null,2));