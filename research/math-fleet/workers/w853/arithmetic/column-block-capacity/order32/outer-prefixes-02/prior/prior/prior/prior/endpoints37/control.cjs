"use strict";
const assert=require("node:assert/strict"),{pairBound}=require("./pair-price"),F=require("./stock-inputs.json"),api=require("./loader")(F);
const log=api.get("./tangent").logBounds;
function perm(n,p,rs=Array.from({length:n},(_,i)=>i),cs=rs){if(!rs.length)return 1n;return cs.reduce((s,c,k)=>s+BigInt(p[Math.abs(rs[0]-c)])*perm(n,p,rs.slice(1),cs.filter((_,j)=>j!==k)),0n);}
function bank(p){const n=p.length,all=Array.from({length:n},(_,i)=>i),P=perm(n,p),weights=[0n];for(let d=1;d<n;d++){let w=0n;for(let i=0;i<n-d;i++)w+=2n*BigInt(p[d])*perm(n,p,all.filter(x=>x!==i),all.filter(x=>x!==i+d));weights.push(w);}return {inner:p,permanent:String(P),weights:weights.map(String)};}
const all=[];let count=0,strictImprovements=0,strictSigns=0;
for(let n=4;n<=7;n++){const idx=Array.from({length:n},(_,i)=>i),A=idx.slice();[A[1],A[2]]=[A[2],A[1]];const ref=bank(A),P=BigInt(ref.permanent),natural=perm(n,idx),M=new Map();
 const get=(n,p,r,c)=>{const k=[...r,...c].join(",");if(!M.has(k))M.set(k,perm(n,p,idx.filter(x=>!r.includes(x)),idx.filter(x=>!c.includes(x))));return M.get(k);};
 const boxes=[];for(let i=0;i<n-1;i+=2)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)boxes.push([i,i+1,a,b]);
 for(let j=1;j<n;j++)for(let k=j;k<n;k++){const p=idx.slice();[p[j],p[k]]=[p[k],p[j]];const z=pairBound({reference:ref,profile:p,natural,boxes,logBounds:log,minor:get}),exact=perm(n,p);
  assert(BigInt(z.score)<=P*log(exact,natural)[1]);assert(BigInt(z.score)>=BigInt(z.initial));if(z.strict){assert(exact>natural);strictSigns++;}if(BigInt(z.score)>BigInt(z.initial))strictImprovements++;count++;}
 all.push({n,doubleMinors:M.size});}
assert(strictImprovements>0);console.log(JSON.stringify({count,strictImprovements,strictSigns,controls:all}));