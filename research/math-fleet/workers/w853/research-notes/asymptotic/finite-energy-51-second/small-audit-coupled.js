"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),{domain,compare}=require("./affine-quota");
const project=__dirname,col=path.join(project,"arithmetic/column-block-capacity"),anchorize=require(path.join(__dirname,"fixed-law52.js")).anchor52,log=require(path.join(col,"tangent.js")).logBounds;
const sources={};for(const k of ["tangent","four-block-certificate"])sources[k+".js"]=fs.readFileSync(path.join(col,k+".js"),"utf8");
function runtime(o){const cache={};function get(k){k=k.replace(/^\.\//,"");if(!cache[k]){const m={exports:{}};new Function("module","require",o.sources[k+".js"])(m,get);cache[k]=m.exports;}return cache[k];}return {get};}
function permanent(f){const N=1<<f.length,x=Array(N).fill(0n);x[0]=1n;for(let s=0;s<N-1;s++){let i=0;for(let t=s;t;t&=t-1)i++;for(let j=0;j<f.length;j++)if(!(s&(1<<j)))x[s|(1<<j)]+=x[s]*BigInt(f[Math.abs(i-j)]);}return x.at(-1);}
const out=[];
for(let n=5;n<=8;n++){
 const id=Array.from({length:n},(_,i)=>i),P=permanent(id),g=[n>>1,n-(n>>1)],anchor=anchorize({sources,natural:{naturalPermanent:String(P)}},runtime,id,g);
 const cases=new Map(),f=id.slice();let total=0,checks=0,domains=0;
 function rec(d){
  if(d===n){
   const L=f.reduce((v,j,i)=>v+(j-i)**2,0);if(L===0)return;total++;
   const num=permanent(f),lowerLog=log(num,P)[0],par=total%5;
   for(const p of [0,Math.min(2,n-1),n-2]){
    if(p===n-2&&par!==1)continue;
    const fixing=f.slice(1,p+1).map((v,i)=>[i+1,v]),key=[L,...f.slice(1,p+1)].join(':');
    let r=cases.get(key);if(!r){const dom=require("./exact-domain").exactDomain(n,L,fixing,domain);assert(dom);
     const c=id.map((_,i)=>(19*i*i+17*L+13*p)%31-15),b=compare(anchor,dom,log);
     r={b,c,forms:dom.forms,lo:dom.lower(c),hi:dom.upper(c)};cases.set(key,r);domains++;
    }
    const s=r.c.reduce((v,k,i)=>v+k*f[i],0);assert(r.lo<=s&&s<=r.hi);
    if(r.b.feasible){assert(BigInt(r.b.lower)*(1n<<70n)<=BigInt(r.b.unit)*lowerLog);for(const form of r.forms){const affine=form.offset+form.coeff.reduce((s,x,d)=>s+x*f[d],0);assert(BigInt(affine)*(1n<<70n)<=BigInt(r.b.unit)*lowerLog);}checks++;}
   }
   return;
  }for(let j=d;j<n;j++){[f[d],f[j]]=[f[j],f[d]];rec(d+1);[f[d],f[j]]=[f[j],f[d]];}
 }
 rec(1);out.push({n,permutations:total,domains,checks});
}
console.log(JSON.stringify(out));
