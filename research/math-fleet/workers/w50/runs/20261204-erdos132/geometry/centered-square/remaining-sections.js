'use strict';
const B=require('../four-six-ruler/observer-bank.js'),E=require('../four-six-ruler/real-field.js'),R=require('../four-six-ruler/double-real.js'),A=require('./seed-classes.js'),F=require('./full-seed.js'),V=require('./two-variable-sections.js');
const I=require('../six-higher-model-nine-real-census.js'),{int}=I;
function exactGrade(L,D,zero,positive){
 if(L.some(p=>!positive(p)||zero(p))||L.some((p,i)=>L.slice(0,i).some(q=>zero(F.sub(p,q)))))return {positive:false,n:0,hit:false};
 const sites=[],count=L.map(()=>0),has=q=>L.some(k=>zero(F.sub(q,k)));
 for(let i=0;i<L.length;i++){if(zero(F.sub(L[i],[D])))continue;const m=F.add(L[i],[D]);for(const a of L){const X=F.sub(m,a);if(zero(X)||!has(F.add(m,X)))continue;
  for(const b of L){const Y=F.sub(m,b);if(zero(Y)||!has(F.add(m,Y))||!zero(F.sub(F.add(F.sq(X),F.sq(Y)),F.sc(L[i],4n*D))))continue;sites.push({i,X,Y});count[i]++;}}}
 if(count.reduce((a,n)=>a+Math.min(4,n),0)<12)return {positive:true,n:sites.length,hit:false};
 const edges=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j],q=F.add(F.sq(F.sub(a.X,b.X)),F.sq(F.sub(a.Y,b.Y)));edges[i][j]=L.some(v=>zero(F.sub(q,F.sc(v,4n*D))));}
 function visit(ids,n,counts){if(n>=12)return true;for(let j=0;j<ids.length&&n+ids.length-j>=12;j++){const k=ids[j],a=sites[k].i;if(counts[a]===4)continue;counts[a]++;const hit=visit(ids.slice(j+1).filter(v=>edges[v][k]),n+1,counts);counts[a]--;if(hit)return true;}return false;}
 return {positive:true,n:sites.length,hit:visit(sites.map((_,i)=>i),0,Array(L.length).fill(0))};
}
function knownTerminal(L,D,t){
 const p=t.p,zero=q=>!q.length||B.P.divZ(q,p)!==null,at=q=>q.reduceRight((a,v)=>I.plus(I.times(a,t.I),int(v)),int(0)),positive=q=>at(q)[1]>0n;
 const ext=new Map(),add=q=>ext.set(q.join(),q),den=4n*D*D,K=L.map(q=>F.sc(q,4n*D));
 for(const x of L){add(F.sc(F.sub(x,[2n*D]),4n*D));for(const y of L){add(F.sc(F.sub(F.add(x,y),[2n*D]),2n*D));add(F.sc(F.sub(F.add(F.sc(x,2),[2n*D]),y),4n*D));}}
 const sites=[],has=q=>L.some(v=>zero(F.sub(q,v)));for(const x of L){const m=F.add(x,[D]);for(const a of L){const X=F.sub(m,a);if(zero(X)||!has(F.add(m,X)))continue;
  for(const b of L){const Y=F.sub(m,b);if(zero(Y)||!has(F.add(m,Y))||!zero(F.sub(F.add(F.sq(X),F.sq(Y)),F.sc(x,4n*D))))continue;sites.push({X,Y});}}}
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)add(F.add(F.sq(F.sub(sites[i].X,sites[j].X)),F.sq(F.sub(sites[i].Y,sites[j].Y))));
 let valid=0,max=0;const hits=[];for(const z of [null,...ext.values()]){const q=exactGrade(z===null?K:[...K,z],den,zero,positive);if(q.positive)valid++;max=Math.max(q.n,max);if(q.hit)hits.push(z?z.map(String):['seven']);}
 return {candidates:ext.size+1,valid,max,hits};
}
function run(data){const pairs=A.initial().pairs,bank=R.realBank(),fixed=[],curves=[];
 for(const row of data.rows){const z=pairs[row.i],L=V.encoded(z.L);
  if(row.u.length&&row.v.length){let boxes=0,valid=0,max=0;const hits=[];
   for(const u of bank.roots(row.u.map(BigInt)))for(const v of bank.roots(row.v.map(BigInt))){if(u.I[1]<=0n||v.I[1]<=0n)continue;boxes++;
    const eq=E.evaluator(u,v),positive=p=>R.at(p,u.I,v.I)[1]>0n,grade=exactGrade(L,z.s.D,eq,positive);if(grade.positive)valid++;max=Math.max(grade.n,max);if(grade.hit)hits.push([u.I.map(String),v.I.map(String)]);}
   fixed.push({i:row.i,boxes,valid,max,hits});}
  for(const c of row.curves){if(c.length!==1||z.L.slice(0,7).some(q=>q[2])||z.L[7].join()!==[0n,0n,z.s.D].join())throw Error('unexpected parametric curve');
   for(const t of F.roots(c[0].map(BigInt))){const out=knownTerminal(z.L.slice(0,7).map(q=>B.P.nztrim(q.slice(0,2))),z.s.D,t);curves.push({i:row.i,root:t.I.map(String),...out});}}
 }
 return {fixed,curves};
}
module.exports={exactGrade,knownTerminal,run};