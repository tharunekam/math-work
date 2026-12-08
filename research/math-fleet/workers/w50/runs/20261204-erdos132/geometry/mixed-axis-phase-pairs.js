'use strict';
const fs=require('fs'),path=require('path'),{mixedAxisObservers}=require('./five-circular-eight-three-mixed-axis.js');
const {S,int,frac,plus,minus,neg,times,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {dist,divide,square,zadd,zbar}=require('./six-higher-model-one-real-intervals.js'),{core}=require('./five-circular-eight-three-real-populations.js');
const dot=(a,b)=>plus(times(a[0],b[0]),times(a[1],b[1])),det=(a,b)=>minus(times(a[0],b[1]),times(a[1],b[0])),scale=(a,v)=>a.map(x=>times(x,v)),div=(a,b)=>b[0]>0n?divide(a,b):b[1]<0n?neg(divide(a,neg(b))):null;
function sites(A,word){
 const [,mode,h,c,d]=word,dir=zadd(A[0],A[2]),fixed=mode?1:0,j=mode?0:1,l=3,b=plus(square(dir[0]),square(dir[1])),u=dot(dir,A[fixed]),H=[dist(A[0],A[1]),dist(A[2],A[3]),dist(A[0],A[3]),dist(A[0],A[2])];
 if(b[0]<=0n)return null;
 const v=radical(minus(square(u),times(b,minus(int(1),H[h]))));if(!v)return [];
 const candidates=[],den=det(A[c],A[d]);for(const z of [v,neg(v)]){
  const X=scale(dir,divide(plus(u,z),b)),dc=dist(X,A[j]),dd=dist(X,A[l]),a=minus(int(1),frac(dc,2n)),targetB=minus(int(1),frac(dd,2n));
  const x=div(minus(times(a,A[d][1]),times(targetB,A[c][1])),den),y=div(minus(times(targetB,A[c][0]),times(a,A[d][0])),den);if(!x||!y)return null;
  const R=[x,y];if(!over(plus(square(x),square(y)),int(1)))continue;
  const moving=A.map(t=>dist(t,R));if(![...H,...moving].some(h=>over(h,dist(X,R))))continue;candidates.push(R);}
 return candidates;
}
function run(dir,lo,hi,options={}){const P=JSON.parse(fs.readFileSync(path.join(dir,options.first||'native-physical','supports.json'))).supports,Q=JSON.parse(fs.readFileSync(path.join(dir,'reverse','supports.json'))).supports,torsion=new Set(JSON.parse(fs.readFileSync(path.join(dir,'torsion-traces.json'))).map(v=>v.join())),B=options.bank||mixedAxisObservers(),gradeSites=options.sites||sites,qBins=new Map(),points=(row)=>row.realRoots.map((z,i)=>{const t=z.map(BigInt),x=frac(t,2n);return {i,t,p:[x,radical(minus(int(1),square(x)))]};});
 for(const [j,r] of Q.entries())for(const id of r.recordIds){if(!qBins.has(id))qBins.set(id,[]);qBins.get(id).push({j,roots:points(r),tor:torsion.has(r.poly.join())});}
 const out=[];for(let k=lo;k<Math.min(P.length,hi);k++){const row=P[k],pT=torsion.has(row.poly.join()),roots=points(row),res={k,total:0,torsion:0,collision:0,rejected:0,physical:0,upper:0,residual:[]};
 for(const p of roots)for(const id of row.recordIds)for(const qRow of qBins.get(id)||[])for(const q of qRow.roots){
  res.total+=2;if(pT&&qRow.tor){res.torsion+=2;continue;}
  // Irreducible trace factors are sign-normalized. Exact equal/opposite trace
  // vertices have the same first two squared core chord values.
  if((p.t[0]===q.t[0]&&p.t[1]===q.t[1]&&row.poly.join()===Q[qRow.j].poly.join())||
    (p.t[0]===-q.t[1]&&p.t[1]===-q.t[0]&&row.poly.every((v,i)=>BigInt(v)===(i%2===(row.poly.length-1)%2?1n:-1n)*BigInt(Q[qRow.j].poly[i]||0))&&row.poly.length===Q[qRow.j].poly.length)){res.collision+=2;continue;}
  for(let s=0;s<2;s++){const qpoint=s?zbar(q.p):q.p,A=[p.p,zbar(p.p),qpoint,zbar(qpoint)],R=gradeSites(A,B.records[id].word);if(R&&!R.length){res.rejected++;continue;}let bound=0;
   if(R){const C=core(p.p,qpoint);for(const phase of R){const n=C.population(phase,null,56);if(n==null||n>=12){bound=12;break;}bound=Math.max(bound,n);}}
   if(R&&bound<12){res.physical++;res.upper=Math.max(res.upper,bound);}else res.residual.push([p.i,id,qRow.j,q.i,s]);}}
 out.push(res);}
 return out;}
module.exports={run};
if(require.main===module){const [dir,first,last,dest]=process.argv.slice(2);fs.writeFileSync(dest,JSON.stringify(run(dir,Number(first),Number(last))));}
