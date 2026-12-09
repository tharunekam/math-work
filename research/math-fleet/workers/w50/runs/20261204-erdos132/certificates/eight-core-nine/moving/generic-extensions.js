'use strict';
const {trim,add,sub,mul,scale,square,primitive,gcd,quotient,radical,key,one,gcdInt}=require('./polynomial.js');
function rawDivide(a,b){
 const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(a.length>=b.length){const k=a.length-b.length,z=a.at(-1)/b.at(-1);
  if(z*b.at(-1)!==a.at(-1))throw Error('inexact integral division');
  q[k]=z;a=sub(a,[...Array(k).fill(0n),...scale(b,z)]);}
 if(a.length)throw Error('nonzero remainder');return trim(q);
}
function normTuple(v){
 const g=v.reduce(gcd,[]);if(g.length>1)v=v.map(a=>rawDivide(a,g));
 const d=v.flat().reduce(gcdInt,0n)*(v.at(-1).at(-1)<0n?-1n:1n);return v.map(a=>a.map(x=>x/d));
}
function genericGrade(model,data,cap=9){
 const [A,B,C]=model.form;
 const norm=(x,y)=>add(add(scale(square(x),A),scale(mul(x,y),B)),scale(square(y),C));
 const sites=model.pins.map(([x,y])=>[x,y,one]), pinCount=sites.length;
 const sitesSeen=new Set(sites.map(p=>p.map(z=>z.join(',')).join('/')));
 function insert(x,y,h){const t=normTuple([x,y,h]),k=t.map(z=>z.join(',')).join('/');
  if(!sitesSeen.has(k)){sitesSeen.add(k);sites.push(t);}}
 for(const {point} of data.generic){
  const [x,y,dx,dy,h,H]=point.map(p=>p.map(BigInt));if(dx.length||dy.length||H.length)throw Error('nonrational generic branch');
  for(const [xx,yy,hh] of model.images(x,y,h))insert(xx,yy,hh);
 }
 const labels=[],ids=new Map();
 function label(a,b){const z=normTuple([a,b]),k=z.map(v=>v.join(',')).join('/');
   if(!ids.has(k)){ids.set(k,labels.length);labels.push(z);}return ids.get(k);}
 const old=model.old.map(p=>label(p,one)), novelCount=cap-old.length+1;
 const rows=sites.map(([x,y,h],i)=>sites.slice(0,i).map(([z,w,d])=>label(norm(sub(mul(x,d),mul(z,h)),sub(mul(y,d),mul(w,h))),square(mul(d,h)))));
 const exceptional=new Map(data.supports.map(f=>[f.join(','),f]));
 const bad=data.forbidden.map(BigInt),memo=new Set(),selected=sites.slice(0,pinCount).map((_,i)=>i);
 function collision(i,j){if(j>i)[i,j]=[j,i];const token=i+','+j;if(memo.has(token))return;memo.add(token);
  const [a,b]=labels[i],[c,d]=labels[j],p=radical(sub(mul(a,d),mul(c,b)));if(p.length<2)return;
  const f=quotient(p,gcd(p,bad));if(f.length>1)exceptional.set(key(f),f.map(String));}
 let visited=0,frontier=0,max=0;
 function descend(start,known){
  visited++;max=Math.max(max,selected.length);
  for(let j=start;j<sites.length;j++){
    const next=new Set(known);for(const i of selected)next.add(rows[j][i]);
    if(next.size<=cap){selected.push(j);descend(j+1,next);selected.pop();}else{
      frontier++;const n=[...next].filter(i=>!old.includes(i)).slice(0,novelCount);
      for(let u=0;u<n.length;u++)for(const i of [...old,...n.slice(0,u)])collision(n[u],i);
    }
  }
 }
 descend(pinCount,new Set(old));
 return {generic:sites.length-pinCount,allLabels:labels.length,visited,frontier,max,exceptional:[...exceptional.values()]};
}
function divisors(n){if(n<0n)n=-n;const D=[];
 for(let i=1n;i*i<=n;i++)if(n%i===0n){D.push(i);if(i*i!==n)D.push(n/i);}
 return D;}
function factor7(f){
 f=radical(f);if(f.length<=2)return f.length===2?[f]:[];
 function check(v){
  const a=primitive(v);let b;try{b=quotient(f,a);}catch(e){if(!/inexact|nonintegral/.test(String(e)))throw e;return null;}
  return [...factor7(a),...factor7(b)];
 }
 if(!f[0])return check([0n,1n]);
 const tops=divisors(f.at(-1)),tails=divisors(f[0]).flatMap(x=>[x,-x]);
 for(const a of tops)for(const d of tails){const h=check([d,a]);if(h)return h;}
 if(f.length>=5){
  const at1=f.reduce((a,b)=>a+b,0n),val=divisors(at1).flatMap(x=>[x,-x]);
  for(const a of tops)for(const d of tails)for(const y of val){const h=check([d,y-d-a,a]);if(h)return h;}
  if(f.length>=7){
   const atM=f.reduce((a,b,i)=>a+(i%2?-b:b),0n),vm=divisors(atM).flatMap(x=>[x,-x]);
   for(const a of tops)for(const d of tails)for(const p of val)for(const m of vm){
    if((p-m)%2n!==0n)continue;const h=check([d,(p-m)/2n-a,(m+p)/2n-d,a]);if(h)return h;
   }
  }
 }
 if(f.length>8)throw Error('higher-degree factorization needed');return [f];
}
module.exports={genericGrade,factor7,normTuple};
