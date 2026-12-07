'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
const data=require('./three-cap-skew-measures.json');
function actualFrames(m) {
 const out=new Map,perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]];
 for(const line of m.lines)for(const e of perms(line)){
  const ps=m.pasches.filter(P=>P.includes(line));
  const color=x=>{const p=ps.find(P=>P.flat().includes(x));return p?e.findIndex(a=>!p.some(l=>l.includes(a)&&l.includes(x))):-1;};
  for(let y=0;y<13;y++)if(!e.includes(y)){
   const z=e.map(a=>m.op[a][y]),h=e.map(a=>m.pasches.filter(P=>P.includes(m.lines.find(l=>l.includes(a)&&l.includes(y)))).length);
   const c=e.map((_,i)=>{const j=(i+1)%3,k=(i+2)%3;return Number(m.op[e[j]][z[k]]===m.op[e[k]][z[j]]);});
   const v=[color(y),...z.map(color),...h,ps.length,...c];out.set(v.join(','),v);
  }
 }
 return [...out.values()];
}
function typeF(f){return [f[7],Number(f[0]>=0),f.slice(1,4).filter(x=>x>=0).length,f.slice(4,7).filter(x=>x===3).length,f.slice(8).reduce((s,x)=>s+x,0)].join(',');}
function reciprocal(v,w){for(let i=1;i<3;i++)for(let j=0;j<i;j++)if(v[i]>=0&&v[i]===v[j]){
 const u=3-i-j,ends=[0,1,2].filter(x=>x!==v[i]);if((w[ends[0]]===u)!==(w[ends[1]]===u))return false;
}return true;}
const cap=v=>v[0]<0||v.some(x=>x!==v[0]);
function horizontal(p,w){return w.every((t,i)=>t<0||p[t][0]<0||p.some((r,j)=>j!==t&&r[i+1]!==p[t][0]));}
function tester(p,q){
 const v=p.map(f=>f[0]),w=q.map(f=>f[0]);if(!cap(v)||!cap(w)||!reciprocal(v,w)||!reciprocal(w,v)||!horizontal(p,w)||!horizontal(q,v))return false;
 const mutual=[0,1,2].flatMap(i=>w[i]>=0&&v[w[i]]===i?[[i,w[i]]]:[]);
 for(let i=1;i<mutual.length;i++)for(let j=0;j<i;j++){
  const a=3-mutual[i][0]-mutual[j][0],b=3-mutual[i][1]-mutual[j][1];if(p[b][8+a]&&q[a][8+b])return false;
 }
 return true;
}
function census(F){
 const seq=[-1,0,1,2].flatMap(a=>[-1,0,1,2].flatMap(b=>[-1,0,1,2].map(c=>[a,b,c]))),frames=[...new Set(F.map(f=>f.slice(0,4).join(',')))].map(s=>s.split(',').map(Number)),options=new Map;
 for(const a of frames)for(const b of frames)for(const c of frames){const p=[a,b,c],v=p.map(x=>x[0]).join(',');if(!options.has(v))options.set(v,[]);options.get(v).push(p);}
 function fresh(v,w){for(let i=1;i<3;i++)for(let j=0;j<i;j++)if(v[i]>=0&&v[i]===v[j]){
  const u=3-i-j,s=v[i],z=v[u];if(z>=0&&s!==z&&w[3-z-s]===u)return false;}return true;}
 const counts={all:0,previous:0,caps:0,newRule:0,allSixFrames:0};
 for(const v of seq)for(const w of seq){counts.all++;if(!reciprocal(v,w)||!reciprocal(w,v))continue;counts.previous++;
  if(!cap(v)||!cap(w))continue;counts.caps++;if(!fresh(v,w)||!fresh(w,v))continue;counts.newRule++;
  if(options.get(v.join(',')).some(p=>horizontal(p,w))&&options.get(w.join(',')).some(q=>horizontal(q,v)))counts.allSixFrames++;}
 return counts;
}
function features(p,q,types){
 function one(v){const a=types.map(f=>v.filter(z=>z.typ===f).length);return [...a,...a.flatMap((x,i)=>a.slice(i).map((y,j)=>j?x*y:x*(x-1)/2))];}
 const l=one(p),r=one(q);const c=Array(15).fill(0);
 function state(f,i){const h=f[4+i]===3,mark=f[0];if(h&&mark===i)throw Error('high self');return h?(mark<0?3:4):(mark<0?0:mark===i?1:2);}
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){const a=state(p[j],i),b=state(q[i],j),high=Math.max(a,b);c[high*(high+1)/2+Math.min(a,b)]++;}
 return [1,...l.map((x,i)=>x+r[i]),...c];
}
function totals(types,counts,v){
 const mixed=78-v,s=types.map(t=>780*counts[t]),pairs=[],sizes=[2,2,1,2,3],cells=[];
 for(let i=0;i<types.length;i++)for(let j=i;j<types.length;j++)pairs.push((i===j?v:types[i][0]===types[j][0]?2*v:2*mixed)*counts[types[i]]*counts[types[j]]);
 for(let b=0;b<5;b++)for(let a=0;a<=b;a++)cells.push(6*sizes[a]*sizes[b]*((a<3)===(b<3)?v:mixed)*(a===b?1:2));
 return [2600,...s,...pairs,...cells];
}
function localTotals(m,types){
 const counts=[null,null],opposite=m=>{let total=0,max=0;for(let a=0;a<13;a++)for(let b=0;b<a;b++){
 const n=m.pasches.filter(P=>P.flat().includes(a)&&P.flat().includes(b)&&!P.some(l=>l.includes(a)&&l.includes(b))).length;total+=n;max=Math.max(max,n);}assert.equal(max,1);return total;};
 for(const base of m.lines){const ps=m.pasches.filter(P=>P.includes(base)),h=+(ps.length===3),rr=new Map;
  for(let x=0;x<13;x++)if(!base.includes(x)){
   const col=y=>{const P=ps.find(Q=>Q.flat().includes(y));return P?base.findIndex(a=>!P.some(l=>l.includes(y)&&l.includes(a))):-1;};
   const joins=base.map(a=>m.op[a][x]),hs=base.map(a=>m.pasches.filter(P=>P.includes(m.lines.find(l=>l.includes(a)&&l.includes(x)))).length);
   const com=base.map((_,i)=>{const j=(i+1)%3,k=(i+2)%3;return +(m.op[base[j]][joins[k]]===m.op[base[k]][joins[j]]);});
   const t=typeF([col(x),...joins.map(col),...hs,ps.length,...com]);rr.set(t,(rr.get(t)||0)+1);
  }
  if(!counts[h])counts[h]=rr;else for(const t of types)assert.equal(counts[h].get(t)||0,rr.get(t)||0);
  for(const a of base)for(const b of base)if(a!==b){const cell=[0,0,0];for(const e of m.lines.filter(l=>l!==base&&l.includes(a))){
   const P=m.pasches.find(Q=>Q.includes(e)&&Q.flat().includes(b));const mark=P?e.find(y=>!P.some(l=>l.includes(y)&&l.includes(b))):-1;
   cell[mark===-1?0:mark===a?1:2]++;}
   assert.deepEqual(cell,h?[2,0,3]:[2,2,1]);}
 }
 return {counts:Object.fromEntries(types.map(t=>[t,(counts[0].get(t)||0)+(counts[1].get(t)||0)])),opposites:models.map(opposite)};
}
function rank(cols){const p=1009,b=[];
 for(const c of cols){const v=c.map(y=>y%p);for(let j=0;j<v.length;j++)if(v[j]){
  if(!b[j]){let z=1;while(z*v[j]%p!==1)z++;b[j]=v.map(y=>y*z%p);break;}
  const n=v[j];for(let k=j;k<v.length;k++)v[k]=(v[k]+p*p-n*b[j][k])%p;}}
 return b.filter(Boolean).length;}
const F=actualFrames(models[0]),types=Object.keys(data.orbitCounts),checks=localTotals(models[0],types);
assert.deepEqual(checks.counts,data.orbitCounts);for(const f of F)f.typ=typeF(f);
const counts=census(F);assert.deepEqual(Object.values(counts),[4096,2548,2461,2389,2389]);
const measures=[];for(const c of data.measures){
 const target=totals(types,data.orbitCounts,c.v),den=BigInt(c.denominator),s=target.map(()=>0n),columns=[];
 for(const row of c.points){const p=row.p.map(i=>F[i]),q=row.q.map(i=>F[i]),weight=BigInt(row.weight);assert.ok(weight>0n&&tester(p,q));
  const v=features(p,q,types);columns.push(v);v.forEach((x,j)=>s[j]+=weight*BigInt(x));}
 target.forEach((x,i)=>assert.equal(s[i],den*BigInt(x)));
 measures.push({v:c.v,tuples:c.points.length,denominator:c.denominator,coordinates:target.length,rankMod1009:rank(columns)});}
console.log(JSON.stringify({frameTypes:F.length,oppositePairTotals:checks.opposites,counts,measures},null,2));
