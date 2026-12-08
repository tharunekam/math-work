'use strict';
const A=require('./low-fresh.js');
function terminal(labels){
 const known=new Set(labels.map(z=>A.key(A.R(z)))),bank=new Map();
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(const a of labels)for(const b of labels){
  const x=A.R(j*j-i*i+a-b,2*(j-i)),h=A.sub(A.R(a),A.sq(A.sub(x,A.R(i))));if(h[0]<=0n)continue;
  const v=A.pins.map(n=>A.key(A.add(A.sq(A.sub(x,n)),h))),extra=[...new Set(v.filter(n=>!known.has(n)))];if(extra.length+known.size>8)continue;
  for(const e of [-1,1])bank.set([A.key(x),A.key(h),e].join(','),{x,h,v,e,extra});
 }
 const pts=[...bank.values()],edges=pts.map((p,i)=>pts.slice(0,i).map(q=>A.dist(p,q)));
 const initial={};for(const n of [1,1,1,4,4,9]){const k=A.key(A.R(n));initial[k]=(initial[k]||0)+1;}
 let big=0,fail=0,peak=0,minmax=0,secondMax=0;const byOrder={};
 function visit(S,pool,P,C){
  peak=Math.max(peak,S.length);
  if(S.length>=13){big++;const n=S.length+4,counts=Object.values(C).sort((a,b)=>a-b),m=counts[0],second=counts[1];minmax=Math.max(minmax,m);secondMax=Math.max(secondMax,second);if(second===undefined||second>n)fail++;byOrder[n]=(byOrder[n]||0)+1;}
  for(let j=0;j<pool.length&&S.length+pool.length-j>=13;j++){
   const w=pool[j],newColours=[...pts[w].v,...S.map(i=>edges[w][i])],allowed=new Set([...P,...newColours]);
   if(allowed.size>8)continue;
   const next=pool.slice(j+1).filter(x=>new Set([...allowed,...pts[x].extra,...S.map(i=>edges[x][i]),edges[x][w]]).size<=8);
   const freq={...C};for(const k of newColours)freq[k]=(freq[k]||0)+1;
   visit([...S,w],next,allowed,freq);
  }
 }
 visit([],pts.map((_,i)=>i),known,initial);return {labels,pool:pts.length,big,fail,peak,minmax,secondMax,byOrder};
}
module.exports={terminal};