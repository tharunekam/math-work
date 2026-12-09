'use strict';
const z0=[],one=[1n],t=[0n,1n],two=[2n];
function trim(p){while(p.length&&!p.at(-1))p.pop();return p;}
function add(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));}
const scale=(a,c)=>trim(a.map(x=>x*c)), sub=(a,b)=>add(a,scale(b,-1n));
function mul(a,b){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);}
const abs=a=>a<0n?-a:a, igcd=(a,b)=>b?igcd(b,a%b):abs(a);
function prim(p){p=trim(p.slice());if(!p.length)return [];let g=p.reduce(igcd,0n)*(p.at(-1)<0n?-1n:1n);return p.map(c=>c/g);}
function gcd(a,b){a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const u=a.at(-1),v=b.at(-1),k=a.length-b.length;a=prim(sub(scale(a,v),[...Array(k).fill(0n),...scale(b,u)]));}[a,b]=[b,a];}return a;}
function div(a,b){let q=[];a=prim(a);b=prim(b);if(!b.length)throw Error('zero division');while(a.length>=b.length){let v=b.at(-1),u=a.at(-1),k=a.length-b.length;q=add(scale(q,v),[...Array(k).fill(0n),u]);a=sub(scale(a,v),[...Array(k).fill(0n),...scale(b,u)]);}if(a.length)throw Error('inexact division');return prim(q);}
const key=a=>a.join(',');
const cheb=[two,t];for(let i=2;i<=221;i++)cheb.push(sub(mul(t,cheb[i-1]),cheb[i-2]));
const cy={1:[-2n,1n],2:[2n,1n]};for(let n=3;n<=220;n++){
 const half=n>>1;let a=n%2?[1n]:[0n];if(n%2){for(let j=1;j<=half;j++)a=add(a,cheb[j]);}else{for(let j=half-1;j>=0;j-=2)a=add(a,j===0?one:cheb[j]);}
 for(let d=3;d<n;d++)if(n%d===0)a=div(a,cy[d]);cy[n]=a;
}
function suppress(f,except){
 let a=prim(f);if(a.length<=1)return a;
 a=div(a,gcd(a,a.slice(1).map((c,i)=>c*BigInt(i+1))));
 for(const d of except){const b=gcd(a,cy[d]);if(b.length>1)a=div(a,b);}return a;
}
function step(req,polys){
 if(polys.some(f=>!f.length))return req;
 const out=new Map();
 for(const h of req)for(const f of polys){const b=gcd(h,f);if(b.length>1)out.set(key(b),b);}
 return [...out.values()];
}
function projectAP(antipodal){
 const lens=antipodal?[[4n],...Array.from({length:4},(_,i)=>sub(two,cheb[i+1])),...Array.from({length:4},(_,i)=>add(two,cheb[i+1]))]:Array.from({length:9},(_,i)=>sub(two,cheb[i+1]));
 const s=antipodal?5:10,del=Array.from({length:antipodal?16:18},(_,i)=>i+1).filter(n=>!antipodal||n/(n%2?1:2)<=8);
 const d=sub(two,t),ds=mul(d,d),area=sub([4n],mul(t,t)),generic=[],finite=[],counts={first:0};
 for(let a=0;a<9;a++)for(let b=0;b<9;b++)for(let c=0;c<9;c++){
  const W=[lens[a],lens[b],lens[c]],C=sub(add(W[0],W[2]),mul(t,W[1])),U=sub(C,mul(d,W[0])),V=sub(C,mul(d,W[1]));
  const F=sub(mul(mul(area,d),sub(C,d)),sub(add(mul(U,U),mul(V,V)),mul(t,mul(U,V))));
  let f=suppress(F,del),req=f.length>1?[f]:[],unlimited=!f.length;
  if(!unlimited&&!req.length)continue;counts.first++;
  for(let j=3;j<s;j++)W.push(add(W[j-3],mul(add(t,one),sub(W[j-1],W[j-2]))));
  let tests=W.slice(3).map(w=>lens.map(v=>sub(w,v)));
  if(antipodal)for(const w of W)tests.push(lens.map(v=>sub(scale(C,2n),mul(d,add(v,w)))));
  for(const polys of tests){
   if(polys.some(g=>!g.length))continue;
   if(unlimited){unlimited=false;req=[...new Map(polys.map(p=>suppress(p,del)).filter(p=>p.length>1).map(p=>[key(p),p])).values()];}
   else req=step(req,polys);
   if(!req.length)break;
  }
  if(unlimited)generic.push([a,b,c]);if(req.length)finite.push({word:[a,b,c],fields:req.map(key)});
 }
 return {antipodal,generic,finite,counts};
}
const rows=[];
for(const anti of [false,true]){const result=projectAP(anti),counts={};
 for(const r of result.finite)for(const f of r.fields){const n=Object.keys(cy).find(n=>key(cy[n])===f);if(!n)throw Error('noncyclotomic candidate');counts[n]=(counts[n]||0)+1;}
 if(result.generic.length)throw Error('generic observer');rows.push({antipodal:anti,counts,first:result.counts.first,finite:result.finite});
}
console.log(JSON.stringify(rows,null,2));
