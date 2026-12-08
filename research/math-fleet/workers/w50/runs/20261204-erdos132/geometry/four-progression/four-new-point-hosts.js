'use strict';
const A=require('./low-fresh.js'),G=require('./four-new-charts.js');
function terminal(labels){
 const known=new Set(labels.map(A.key)),bank=new Map();
 for(const i of [0])for(const j of [1])for(const a of labels)for(const b of labels){
  const x=A.div(A.add(A.R(j*j-i*i),A.sub(a,b)),A.R(2*(j-i))),h=A.sub(a,A.sq(A.sub(x,A.R(i))));if(h[0]<=0n)continue;
  const v=A.pins.map(n=>A.key(A.add(A.sq(A.sub(x,n)),h))),extra=[...new Set(v.filter(n=>!known.has(n)))];if(extra.length+known.size>8)continue;
  for(const e of [-1,1])bank.set([A.key(x),A.key(h),e].join(','),{x,h,v,e,extra});
 }
 const pts=[...bank.values()],edges=pts.map((p,i)=>pts.slice(0,i).map(q=>A.dist(p,q)));
 const initial={};for(const n of [1,1,1,4,4,9]){const k=A.key(A.R(n));initial[k]=(initial[k]||0)+1;}
 let big=0,fail=0,peak=0,minmax=0;const byOrder={};
 function visit(S,pool,P,C){
  peak=Math.max(peak,S.length);
  if(S.length>=13){big++;const n=S.length+4,m=Math.min(...Object.values(C));minmax=Math.max(minmax,m);if(m>n)fail++;byOrder[n]=(byOrder[n]||0)+1;}
  for(let j=0;j<pool.length&&S.length+pool.length-j>=13;j++){
   const w=pool[j],newColours=[...pts[w].v,...S.map(i=>edges[w][i])],allowed=new Set([...P,...newColours]);
   if(allowed.size>8)continue;
   const next=pool.slice(j+1).filter(x=>new Set([...allowed,...pts[x].extra,...S.map(i=>edges[x][i]),edges[x][w]]).size<=8);
   const freq={...C};for(const k of newColours)freq[k]=(freq[k]||0)+1;
   visit([...S,w],next,allowed,freq);
  }
 }
 visit([],pts.map((_,i)=>i),known,initial);return {labels:labels.map(A.key),pool:pts.length,big,fail,peak,minmax,byOrder};
}

function evalLabels(C){
 if(C.length!==3)throw Error('point required');
 const sol=C.map(([n,...v])=>A.R(-n,v.find(x=>x!==0)));
 return G.K.map(e=>e.slice(1).reduce((p,v,i)=>A.add(p,A.mul(A.R(v),sol[i])),A.R(e[0])));
}
function gradePoints(cs){
 const palettes=new Map();for(const C of cs){if(C.length!==3)continue;const K=evalLabels(C);if(K.some(v=>v[0]<=0n))continue;
 const k=K.map(A.key).sort().join(',');if(!palettes.has(k))palettes.set(k,K);}
 const hist={},big=[],all=[];let pools=0;
 for(const K of palettes.values()){const r=terminal(K);pools+=r.pool;hist[r.peak]=(hist[r.peak]||0)+1;if(r.big)big.push(r);if(r.fail)all.push(r);}
 return {count:palettes.size,pools,hist,big,all};
}
module.exports={terminal,evalLabels,gradePoints};