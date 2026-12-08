'use strict';
const A=require('../four-progression/low-fresh.js'),F=require('./palette-charts.js');
function checkedPalette(z,C){
 const [a,b]=C;if(a[1]===0||b[2]===0||a[2]||b[1])throw Error('point not in reduced form');
 let d=a[1]*b[2],K=z.K.map(([c,u,v])=>c*d-u*a[0]*b[2]-v*b[0]*a[1]);d*=z.D;
 const gcd=(r,s)=>s?gcd(s,r%s):Math.abs(r),g=K.reduce(gcd,d);d/=g;K=K.map(k=>k/g).sort((a,b)=>a-b);
 if(new Set(K).size!==8||K[0]<=0)return null;if(![d,...K].every(Number.isSafeInteger))throw Error('unsafe rational label');return {d,K};
}
function positions({d,K}){
 const colors=new Set(K),points=[];
 for(const a of K)for(const b of K){const X=d+a-b,L=[a,b,a+4*d-2*X,a+16*d-4*X],h=4*d*a-X*X;if(!Number.isSafeInteger(h))throw Error('unsafe squared height');
  if(h>0&&L.every(v=>colors.has(v)))points.push({X,h,L});
 }return points;
}
function fullHost(palette){
 const {d,K}=palette,pts=positions(palette);if(pts.length<7)return {unsigned:pts.length,big:0};
 const v=pts.flatMap(p=>[1,-1].map(e=>({...p,e}))),edges=v.map(()=>[]);
 for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){
  const a=v[i],b=v[j],h=BigInt(a.h)*BigInt(b.h),r=A.isqrt(h),m=4n*BigInt(d)*BigInt(a.L[0]+b.L[0])-2n*BigInt(a.X)*BigInt(b.X);
  const val=m-2n*BigInt(a.e*b.e)*r;
  edges[i][j]=r*r===h?K.findIndex(k=>4n*BigInt(d)*BigInt(k)===val):-1;
 }
 function count(S){const cnt=K.map(()=>0);
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)cnt[K.indexOf(d*(F.P[i]-F.P[j])**2)]++;
  for(let j=0;j<S.length;j++){const k=S[j];for(const s of v[k].L)cnt[K.indexOf(s)]++;for(let t=0;t<j;t++)cnt[edges[k][S[t]]]++;}
  return cnt.filter(n=>n).sort((a,b)=>a-b);
 }
 let big=0,fail=0,low1=0,low2=0;const orders={};
 function visit(S,pool){
  if(S.length>=13){const c=count(S),n=S.length+4;big++;low1=Math.max(low1,c[0]);low2=Math.max(low2,c[1]);if(c.length<2||c[1]>n)fail++;orders[n]=(orders[n]||0)+1;}
  for(let j=0;j<pool.length&&S.length+pool.length-j>=13;j++){const k=pool[j];visit([...S,k],pool.slice(j+1).filter(w=>edges[w][k]>=0));}
 }
 visit([],v.map((_,i)=>i));return {unsigned:pts.length,big,fail,low1,low2,orders};
}
function pointCensus(){
 const palettes=new Map(),charts=[],lines=[];for(const [i,z]of F.charts().entries()){
  const t=F.catalogue(z);if(t.planes.length>=7)throw Error('unresolved open plane');
  const strong=t.lines.filter(c=>c.rows.length+t.planes.length>=7);for(const r of strong)lines.push({i,C:r.C,known:r.rows.length+t.planes.length});
  charts.push({i,plane:t.planes.length,lines:t.lines.length,points:t.points.length,strong:strong.length});
  for(const c of t.points){const k=checkedPalette(z,c);if(k)palettes.set(k.d+'|'+k.K.join(),k);}
 }
 const eligible=[],large=[];for(const k of palettes.values()){const r=fullHost(k);if(r.unsigned>=7)eligible.push({k,n:r.unsigned});if(r.big)large.push({k,...r});if(r.fail)throw Error('possible one-rare ruler host');}
 return {charts,lines,palettes:palettes.size,eligible,large};
}
module.exports={checkedPalette,positions,fullHost,pointCensus};