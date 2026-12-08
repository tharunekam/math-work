'use strict';
const B=require('./observer-bank.js'),{pg,modp}=require('../six-higher-eight-pin-curve-sieve.js');
const {primitiveZ,gcdZ,divZ,diffZ,prodZ,nztrim}=B.P,M=1n<<512n,prime=65521n;
function field(swap=false){
 const src=B.bank(),f=src.forms.map(v=>({n:B.slice(v.n,M,swap),d:B.slice(v.d,M,swap)})),point=B.pins.map(p=>B.slice(p,M,swap)),gaps=[];
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)gaps.push(diffZ(point[i],point[j]));
 const ident=new Map(),items=[],pairs=new Map(),cache=new Map(),forbidden=new Map();
 const lift=p=>nztrim(p.map(x=>BigInt(modp(Number(x%prime))))).map(Number);
 function get(p){p=primitiveZ(p);const k=p.join();if(ident.has(k))return ident.get(k);const id=items.length;ident.set(k,id);items.push({p,mod:lift(p)});return id;}
 const zero=get([]),one=get([1n]);
 for(let i=0;i<gaps.length;i++){const A=gaps[i],l=[A];for(let j=0;j<i;j++)l.push(diffZ(A,gaps[j]),diffZ(A,gaps[j].map(v=>-v)));
  for(const q of l){const f=primitiveZ(q);if(f.length===2)forbidden.set(f.join(),{f,m:lift(f)});}}
 function strip(p){for(const {f,m}of forbidden.values()){const n=lift(p);if(m.length===2&&(n.length===p.length||m.length===f.length)&&pg(n,m).length===1)continue;
   while(p.length>=2){const q=divZ(p,f);if(!q)break;p=q;}}return p;}
 function diff(i,j){if(i===j)return zero;if(i>j)[i,j]=[j,i];const k=i*f.length+j;if(pairs.has(k))return pairs.get(k);const a=f[i],b=f[j],
   p=strip(diffZ(prodZ(a.n,b.d),prodZ(b.n,a.d))),id=get(p);pairs.set(k,id);return id;}
 function gcd(i,j){if(i===j)return i;if(i===zero||j===one)return j;if(j===zero||i===one)return i;if(i>j)[i,j]=[j,i];
  const a=items[i],b=items[j];if((a.p.length===a.mod.length||b.p.length===b.mod.length)&&pg(a.mod,b.mod).length===1)return one;
  const k=i*1048576+j;if(i>=1048576||j>=1048576)throw Error('gcd key range');if(cache.has(k))return cache.get(k);const d=get(gcdZ(a.p,b.p));cache.set(k,d);return d;}
 const divide=(a,b)=>get(divZ(items[a].p,items[b].p)),squarefree=a=>{const p=items[a].p;if(p.length<2)return a;return divide(a,gcd(a,get(p.slice(1).map((v,i)=>v*BigInt(i+1)))));};
 const lookup=new Map(src.forms.map((v,i)=>[v.k,i])),geom=src.rows.map(r=>({X:B.slice(r.X,M,swap),D:B.slice(r.D,M,swap),H:B.slice(r.H,M,swap),sp:r.spokes.map(v=>lookup.get(v.k))}));
 return {rows:src.rows.map(r=>r.e),geom,f,get,items,diff,gcd,divide,squarefree,one,zero};
}
function atoms(ctx,rows,minimum,forbid){
 const {gcd,divide,squarefree,one,zero}=ctx,parts=[],free=[];
 for(const [i,list]of rows.entries()){if(list.includes(zero)){free.push(i);continue;}
  for(let p of new Set(list)){if(p===one)continue;p=squarefree(p);
   for(const f of forbid){const g=gcd(p,f);if(g!==one)p=divide(p,g);if(p===one)break;}
   if(p===one)continue;
   for(let j=0,n=parts.length;j<n&&p!==one;j++){const a=parts[j],g=gcd(p,a.p);if(g===one)continue;const h=divide(a.p,g);
    if(h===one)a.ids.add(i);else{a.p=h;parts.push({p:g,ids:new Set([...a.ids,i])});}p=divide(p,g);}
   if(p!==one)parts.push({p,ids:new Set([i])});}}
 const retained=parts.filter(p=>p.ids.size+free.length>=minimum);return {free:free.length,maximum:parts.reduce((n,p)=>Math.max(n,free.length+p.ids.size),free.length),large:retained.map(g=>({p:ctx.items[g.p].p.map(String),ids:[...g.ids,...free]}))};
}
function low(C,minimum=7){
 const rows=C.rows.map(([a,b])=>[C.diff(a,b),...Array.from({length:6},(_,i)=>[C.diff(a,i),C.diff(b,i)]).flat()]);
 return atoms(C,rows,minimum,[]);
}
function high(C,i){
 const seed=C.rows[i],K=[0,1,2,3,4,5,...seed],disc=[];for(let j=0;j<K.length;j++)for(let k=0;k<j;k++)if(j>=6)disc.push(C.diff(K[j],K[k]));
 const rows=C.rows.map(r=>{const [a,b]=r,g=K.map(k=>C.diff(a,k)),h=K.map(k=>C.diff(b,k));
  if(g.includes(C.zero))return h;if(h.includes(C.zero))return g;const values=new Set();
  for(const f of g)if(f!==C.one)for(const t of h)if(t!==C.one){const v=C.gcd(f,t);if(v!==C.one)values.add(v);}return [...values];});
 return atoms(C,rows,7,disc);
}
function batch(swap,start,end){const C=field(swap),hits=[];let maximum=0,free=0;
 for(let i=start;i<Math.min(end,C.rows.length);i++){const a=high(C,i);maximum=Math.max(maximum,a.maximum);free=Math.max(free,a.free);if(a.large.length||a.free>=7)hits.push({i,...a});}
 return {swap,start,end:Math.min(end,C.rows.length),maximum,free,hits};}
module.exports={M,field,atoms,low,high,batch};