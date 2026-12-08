'use strict';
const A=require('../four-progression/low-fresh.js'),F=require('./palette-charts.js');
function partial(labels,lowOnly,{pins=F.P,excludeX=null,minimum=13}={}){
 const known=new Set(labels.map(n=>A.key(A.R(n)))),pin=pins.map(n=>A.R(n)),pool=new Map();
 function add(x,h){if(h[0]<=0n||excludeX!==null&&A.key(x)===A.key(A.R(excludeX)))return;const v=pin.map(p=>A.key(A.add(A.sq(A.sub(x,p)),h))),fresh=[...new Set(v.filter(k=>!known.has(k)))];
  if(fresh.length>(lowOnly?2:1))return;
  for(const e of [1,-1])pool.set([A.key(x),A.key(h),e].join(','),{x,h,e,v,fresh});
 }
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const a=pin[i],b=pin[j];
  for(const s of labels)for(const t of labels){
   const x=A.div(A.add(A.sub(A.sq(b),A.sq(a)),A.R(s-t)),A.mul(A.R(2),A.sub(b,a)));add(x,A.sub(A.R(s),A.sq(A.sub(x,a))));}
  if(lowOnly){const x=A.div(A.add(a,b),A.R(2));for(const p of pin)for(const s of labels)add(x,A.sub(A.R(s),A.sq(A.sub(x,p))));}
 }
 const pts=[...pool.values()],D=pts.map((p,i)=>pts.slice(0,i).map(q=>A.dist(p,q))),start={};
 for(let i=0;i<4;i++)for(let j=0;j<i;j++){const k=A.key(A.R((pins[i]-pins[j])**2));start[k]=(start[k]||0)+1;}
 let big=0,fail=0,low1=0,low2=0;const orders={},palettes=new Set();
 function count(S){const cnt={...start};for(let i=0;i<S.length;i++){const k=S[i];for(const d of [...pts[k].v,...S.slice(0,i).map(j=>D[k][j])])cnt[d]=(cnt[d]||0)+1;}return cnt;}
 function visit(S,candidates,L){
  if(S.length>=minimum){big++;const cnt=count(S),a=Object.values(cnt).sort((x,y)=>x-y),n=S.length+4;
   low1=Math.max(low1,a[0]);low2=Math.max(low2,a[1]);if(a.length<2||a[1]>n)fail++;orders[n]=(orders[n]||0)+1;palettes.add(Object.keys(cnt).sort().join(','));}
  for(let j=0;j<candidates.length&&S.length+candidates.length-j>=minimum;j++){
   const k=candidates[j],used=new Set([...L,...pts[k].fresh,...S.map(i=>D[k][i])]);if(used.size>8)continue;
   const next=candidates.slice(j+1).filter(q=>new Set([...used,...pts[q].fresh,...S.map(i=>D[q][i]),D[q][k]]).size<=8);visit([...S,k],next,used);
  }
 }
 visit([],pts.map((_,i)=>i),known);return {labels,lowOnly,signed:pts.length,big,fail,low1,low2,orders,palettes:[...palettes]};
}
module.exports={partial};