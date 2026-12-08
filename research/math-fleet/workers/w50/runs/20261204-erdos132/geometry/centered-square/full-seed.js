'use strict';
const G=require('./affine-words.js'),P=require('../six-higher-model-nine-projection.js'),I=require('../six-higher-model-nine-real-census.js'),{divide}=require('../six-higher-model-one-real-intervals.js');
const {int,plus,neg,minus,times,frac,over,radical}=I,zero=x=>x[0]<=0n&&x[1]>=0n,ratio=(p,q)=>q[0]>0n?divide(p,q):neg(divide(p,neg(q)));
const add=(p,q)=>P.diffZ(p,q.map(t=>-t)),sub=P.diffZ,mul=P.prodZ,sc=(p,k)=>p.map(v=>v*BigInt(k)),sq=p=>mul(p,p);
function roots(input){const p=P.primitiveZ(input);if(p.length<=1)return [];if(p.length===2)return [{p,I:ratio(int(-p[0]),int(p[1]))}];
 if(p.length!==3)throw Error('quadratic parameter required');const [c,b,a]=p,d=b*b-4n*a*c;if(d<0n)return [];
 const z=radical(int(d)),k=z[0]/I.S;if(k*k===d){const out=roots([b-k,2n*a]);if(k)out.push(...roots([b+k,2n*a]));return out;}
 return [-1,1].map(s=>({p,I:ratio(plus(int(-b),s===1?z:neg(z)),int(2n*a))}));}
function gradeColor(L,D,t){
 const v=p=>p.reduceRight((a,b)=>plus(times(a,t.I),int(b)),int(0)),isZero=p=>!p.length||zero(v(p))&&P.divZ(p,t.p)!==null;
 if(L.some(p=>v(p)[1]<=0n||isZero(p))||L.some((p,j)=>L.slice(0,j).some(q=>isZero(sub(p,q)))))return {possible:false,n:0,hit:false};
 const K=L.map(v),sites=[],radii=L.map(()=>0),twoD=2n*D,has=q=>L.some(k=>isZero(sub(q,k)));
 for(let i=0;i<8;i++){const r=L[i];if(isZero(sub(r,[D])))continue;const m=add(r,[D]);for(let a=0;a<8;a++){const X=sub(m,L[a]);if(isZero(X)||!has(add(m,X)))continue;
  for(let b=0;b<8;b++){const Y=sub(m,L[b]);if(isZero(Y)||!has(add(m,Y)))continue;if(!isZero(sub(add(sq(X),sq(Y)),sc(r,4n*D))))continue;sites.push({i,X,Y});radii[i]++;}}
 }
 if(radii.reduce((s,n)=>s+Math.min(4,n),0)<12)return {possible:true,n:sites.length,hit:false};
 const e=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j],dist=add(sq(sub(a.X,b.X)),sq(sub(a.Y,b.Y)));e[i][j]=L.some(q=>isZero(sub(dist,sc(q,4n*D))));}
 function walk(ids,n,counts){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],r=sites[k].i;if(counts[r]>=4)continue;counts[r]++;const hit=walk(ids.slice(j+1).filter(v=>e[v][k]),n+1,counts);counts[r]--;if(hit)return true;}return false;}
 return {possible:true,n:sites.length,hit:walk(sites.map((_,i)=>i),0,Array(8).fill(0))};
}
function fullSeed(){
 const base=G.completeAxes(G.K,3),all=new Map(),third=[...G.types(),...G.types(true)];
 function keep(r){if(!r||r.length<2)return;const s=G.section(r),L=G.K.map(q=>G.pull(q,s));if(L.some(k=>k.every(t=>!t))||new Set(L.map(G.key)).size!==8)return;all.set(r.map(v=>v[1].join()).join('|'),s);}
 for(const l of base.points)keep(l.r);
 for(const h of base.lines)for(const w of third)if(w.r!==3&&w.r!==h.w[0].r){const q=G.rref([...h.r.map(k=>k[1]),...G.affine(G.K,w)]);if(q&&q.length<2)throw Error('unresolved affine plane');keep(q);}
 if(base.flat.length)throw Error('unrestricted secondary word');
 const hits=[];let real=0,positive=0,max=0;for(const s of all.values()){
  const [x,y,r]=s.forms,L=G.K.map(v=>G.pull(v,s)),Q=sub(add(sq(x),sq(y)),sc(r,s.D));
  let field;if(!s.free.length){if(Q.length)continue;field=[{p:[0n,1n],I:int(0)}];}else{if(!Q.length)throw Error('real paraboloid contains an affine line');field=roots(Q);}
  for(const t of field){real++;const z=gradeColor(L,s.D,t);if(z.possible)positive++;max=Math.max(max,z.n);if(z.hit)hits.push({L:L.map(v=>v.map(String)),D:String(s.D),p:t.p.map(String)});}
 }
 return {rankTwoSections:base.points.length,rankOneSecondary:base.lines.length,sections:all.size,real,positive,maxSigned:max,hits};}
module.exports={add,sub,mul,sc,sq,roots,gradeColor,fullSeed};