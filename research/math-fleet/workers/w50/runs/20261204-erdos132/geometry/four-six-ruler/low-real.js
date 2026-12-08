'use strict';
const B=require('./observer-bank.js'),R=require('./double-real.js'),{int,plus,neg,minus,times,frac,over,radical}=require('../six-higher-model-nine-real-census.js'),{square,divide,dist}=require('../six-higher-model-one-real-intervals.js');
const nil=x=>x[0]<=0n&&x[1]>=0n,ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b))),scale=(x,k)=>k>=0n?[x[0]*k,x[1]*k]:[x[1]*k,x[0]*k],tags=require('../four-five-ruler/low-physical.js').tags;
function terms(rect){const l=[];for(let j=0;j<rect.length;j++)for(let i=0;i<rect[j].length;i++){const n=BigInt(rect[j][i]);if(n)l.push([5*j+i,n]);}return l;}
function table(u,v){const U=[int(1),u],V=[int(1),v];for(let i=2;i<=4;i++){U.push(times(U.at(-1),u));V.push(times(V.at(-1),v));}const p=[];
 for(let j=0;j<=4;j++)for(let i=0;i<=4;i++)p[5*j+i]=i+j<=4?times(U[i],V[j]):null;
 const values=M=>{let a=0n,b=0n;for(const [i,n]of M){const q=p[i];if(n>0n){a+=q[0]*n;b+=q[1]*n;}else{a+=q[1]*n;b+=q[0]*n;}}return [a,b];};return values;}
function prep(support){
 const src=B.bank(),geom=src.rows.map(r=>[r.X,r.D,r.H].map(p=>terms(B.decode(p)))),forms=src.forms.map(p=>[terms(B.decode(p.n)),terms(B.decode(p.d))]);
 return {src,geom,forms,charts:support.atoms.map(a=>({terms:terms(a.p),ids:a.ids})),guards:R.guards()};
}
function bound(H,sites,target){if(sites.length<target)return false;
 const adj=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const d=dist(sites[i],sites[j]);adj[i][j]=H.some(k=>over(k,d));}
 function visit(ids,n){if(n>=target)return true;for(let j=0;j<ids.length&&n+ids.length-j>=target;j++)if(visit(ids.slice(j+1).filter(k=>adj[k][ids[j]]),n+1))return true;return false;}
 return visit(sites.map((_,i)=>i),0);
}
function lowOnly(old,objects){if(objects.length<7)return false;const sites=objects.flatMap(p=>[p.y,neg(p.y)].map(y=>({xy:[p.x,y],s:p.sp}))),values=old.slice(),indices=sites.map(p=>p.s.map(x=>{const i=values.length;values.push(x);return i;})),edges=sites.map(()=>[]);
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){edges[i][j]=values.length;values.push(dist(sites[i].xy,sites[j].xy));}
 const col=tags(values),seed=new Set(old.map((x,i)=>col[i])),sp=indices.map(p=>p.map(k=>col[k]));
 function visit(sel,ids,pal){if(sel.length>=13)return true;for(let j=0;j<ids.length&&sel.length+ids.length-j>=13;j++){
  const k=ids[j],next=new Set([...pal,...sp[k],...sel.map(l=>col[edges[k][l]])]);if(next.size>8)continue;
  const tail=ids.slice(j+1).filter(h=>new Set([...next,...sp[h],...sel.map(l=>col[edges[h][l]]),col[edges[h][k]]]).size<=8);
  if(visit([...sel,k],tail,next))return true;}return false;}
 return visit([],sites.map((_,i)=>i),seed);
}
function consider(ctx,q,u,v,val){
 const C=ctx.charts,nominal=new Set();for(const a of C)if(nil(val(a.terms)))for(const i of a.ids)nominal.add(i);if(nominal.size<6)return {nominal:nominal.size,physical:0,low:false,high:[]};
 const K=[],cache=new Map(),points=new Map(),possible=[];
 const color=i=>{if(!cache.has(i)){const [n,d]=ctx.forms[i],den=val(d);if(nil(den))throw Error('undecided form denominator');cache.set(i,ratio(val(n),den));}return cache.get(i);};
 for(let i=0;i<6;i++)K.push(color(i));
 function site(i){if(points.has(i))return points.get(i);const [X,D,H]=ctx.geom[i],s=val(D),j=val(H);if(nil(s))throw Error('undecided position denominator');if(j[1]<=0n){points.set(i,null);return null;}
  const x=ratio(val(X),s),h=divide(j,square(s)),y=radical(h),e=ctx.src.rows[i].e.map(color),p={i,x,h,y,e,sp:e};points.set(i,p);return p;}
 for(const i of nominal){const p=site(i);if(!p)continue;const [a,b]=p.e;if(over(a,b)||K.some(k=>over(a,k)||over(b,k)))possible.push(p);}
 if(possible.length<6)return {nominal:nominal.size,physical:possible.length,low:false,high:[]};
 const low=lowOnly(K,possible),high=[];
 for(let i=0;i<ctx.src.rows.length;i++){const seed=site(i);if(!seed)continue;const H=[...K,...seed.e],others=possible.filter(p=>p.i!==i&&p.e.every(c=>H.some(k=>over(c,k))));if(others.length<6)continue;
  const points=[seed,...others].flatMap(p=>[[p.x,p.y],[p.x,neg(p.y)]]);if(bound(H,points,13))high.push(i);}
 return {nominal:nominal.size,physical:possible.length,low,high};
}
function batch(ctx,data,bank=R.realBank()){
 const stats={products:0,goodShape:0,commonRoot:0,sixNominal:0,sixPhysical:0,maxNominal:0,maxPhysical:0},hits=[];
 for(const q of data.rows){const U=bank.roots(q.u.map(BigInt)),V=bank.roots(q.v.map(BigInt));for(const [i,u]of U.entries())for(const [j,v]of V.entries()){
  stats.products++;if(ctx.guards.some(l=>bank.affine(u,v,l)))continue;stats.goodShape++;const val=table(u.I,v.I);
  if(!nil(val(ctx.charts[q.a].terms))||!nil(val(ctx.charts[q.b].terms)))continue;stats.commonRoot++;
  const z=consider(ctx,q,u,v,val);stats.maxNominal=Math.max(stats.maxNominal,z.nominal);stats.maxPhysical=Math.max(stats.maxPhysical,z.physical);if(z.nominal>=6)stats.sixNominal++;if(z.physical>=6)stats.sixPhysical++;
  if(z.low||z.high.length)hits.push({k:q.k,i,j,low:z.low,high:z.high,n:z.physical});}}
 return {start:data.start,end:data.end,stats,hits};}
module.exports={terms,table,prep,bound,lowOnly,consider,batch};