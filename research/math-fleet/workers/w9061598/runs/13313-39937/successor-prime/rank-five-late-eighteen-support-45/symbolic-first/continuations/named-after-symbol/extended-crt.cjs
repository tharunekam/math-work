"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function postSymbolCRT(h,lo,hi){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const primes=[7,29,41,53,61,73,89,5,17,37,97,101,109,113,11,19,23,31,43,47,59,67,71,79,83,103,107,127,131,137];
 const ap=[17,29,37,41,53,73],bp=[7,5,61,89,97,101],used=new Set([...ap,...bp]),rest=primes.filter(x=>!used.has(x));
 if(![1,3].includes(h)||!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<0||hi<lo||hi+3000000000>Number.MAX_SAFE_INTEGER)throw Error("unsafe range");
 const pow=(x,e,p)=>{let y=1;while(e){if(e%2)y=y*x%p;x=x*x%p;e=Math.floor(e/2);}return y;};
 const masks=new Map();for(const p of primes){const e=(p-1)/(p%4===1?4:2),target=pow(Number(C%BigInt(p)),e,p),v=new Uint8Array(p);
 for(let k=0;k<p;k++){const r=(13313+39936*k)%p;if(r&&pow(r,h*e,p)===target)v[k]=1;}if(v.reduce((a,b)=>a+b,0)!==e)throw Error("wrong class");masks.set(p,v);}
 function wheel(ps){let M=1,v=new Float64Array([0]);for(const p of ps){const m=masks.get(p),lifts=Array.from({length:p},(_,i)=>Array.from({length:p},(_,k)=>k).filter(k=>m[(i+(M%p)*k)%p])),y=new Float64Array(v.length*lifts[0].length);let n=0;for(const u of v)for(const k of lifts[u%p])y[n++]=u+M*k;if(n!==y.length)throw Error("CRT-wheel cardinality");M*=p;v=y;}return {M,v};}
 const A=wheel(ap),B=wheel(bp);let a=BigInt(A.M),b=BigInt(B.M),u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("non-coprime CRT moduli");const BM=BigInt(B.M),mi=(u%BM+BM)%BM;
 for(let i=0;i<B.v.length;i++)B.v[i]=Number(BigInt(B.v[i])*mi%BM);B.v.sort();
 const filters=[];for(let i=0;i<rest.length;i+=3){const ps=rest.slice(i,i+3),M=ps.reduce((a,b)=>a*b,1),v=new Uint8Array(M);v.fill(1);for(const p of ps){const t=masks.get(p);for(let k=0;k<M;k++)if(!t[k%p])v[k]=0;}filters.push({M,v});}
 const lower=(v,x)=>{let l=0,r=v.length;while(l<r){const k=(l+r)>>>1;if(v[k]<x)l=k+1;else r=k;}return l;};
 const rows=[],pass=filters.map(()=>0);let merged=0;
 for(const u of A.v){if(u>hi)continue;let L=Math.max(0,Math.floor((lo-u)/A.M)),R=Math.floor((hi-u)/A.M);while(u+A.M*L<lo)L++;while(L&&u+A.M*(L-1)>=lo)L--;while(u+A.M*R>hi)R--;while(u+A.M*(R+1)<=hi)R++;if(L>R)continue;const s=Number(BigInt(u)*mi%BM),left=L+s,right=R+s;
 for(let shift=Math.floor(left/B.M)*B.M;shift<=right;shift+=B.M){const l=lower(B.v,Math.max(0,left-shift)),r=lower(B.v,Math.min(B.M,right-shift+1));merged+=r-l;
 for(let j=l;j<r;j++){const k=u+A.M*(B.v[j]+shift-s);if(k<lo||k>hi||!Number.isSafeInteger(k))throw Error("CRT endpoint");let i=0;while(i<filters.length&&filters[i].v[k%filters[i].M])pass[i++]++;if(i!==filters.length)continue;const n=13313n+39936n*BigInt(k),rem=C%n;if(!rem)throw Error("actual r factor "+n);rows.push([String(k),String(n),String(rem)]);}}}
 rows.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);return {h,lo:String(lo),hi:String(hi),A:{mod:A.M,entries:A.v.length},B:{mod:B.M,entries:B.v.length},filters:filters.map(x=>x.M),merged,pass,rows};
}
const dir=__dirname, h=Number(process.argv[2]);if(![1,3].includes(h))throw Error("expected 1 or 3");const obj=postSymbolCRT(h,3400000000000000,3964999342316517),want=JSON.parse(fs.readFileSync(path.join(dir,"extended-crt-"+h+".json"),"utf8"));assert.deepEqual(obj,want);
const base=path.resolve(dir,"../../../.."),old=fs.readFileSync(path.join(base,"rank-six-reopened/sixteen/combined-one-symbol/crt-"+h+".txt"),"utf8").trim().split(/\r?\n/).map(l=>l.trim().split(/\s+/)).filter(v=>v.length===3&&v.every(x=>/^\d+$/.test(x))&&BigInt(v[0])>=BigInt(obj.lo)&&BigInt(v[0])<=3695261232714252n).sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
assert.deepEqual(obj.rows.filter(x=>BigInt(x[0])<=3695261232714252n),old);console.log("Verified old and new sign",h,"survivors",obj.rows.length);
