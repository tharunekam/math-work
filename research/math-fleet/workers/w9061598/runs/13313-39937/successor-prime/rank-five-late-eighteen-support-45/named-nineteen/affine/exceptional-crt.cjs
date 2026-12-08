"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function exceptionalCrt(){
 const primes=[5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137],Aps=[11,19,23,29,41,47],Bps=[5,7,17,31,37,43,53],remainder=primes.filter(p=>!Aps.includes(p)&&!Bps.includes(p));
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 function allowed(p){const square=new Uint8Array(p),good=new Uint8Array(p);for(let u=1;u<p;u++)square[u*u%p]=1;for(let k=0;k<p;k++){const r=(13313+39936*k)%p,q=(26626*r+p-1)%p;good[k]=r&&square[q]?1:0;}return good;}
 function wheel(ps){let period=1,entries=new Float64Array([0]);for(const p of ps){const pass=allowed(p),count=pass.reduce((x,y)=>x+y,0),lifts=Array.from({length:p},(_,j)=>Array.from({length:p},(_,k)=>k).filter(k=>pass[(j+(period%p)*k)%p]));
  const next=new Float64Array(entries.length*count);let n=0;for(const a of entries)for(const k of lifts[a%p])next[n++]=a+period*k;if(n!==next.length)throw Error("number of permitted residues");entries=next;period*=p;}
  return {period,entries};}
 const A=wheel(Aps),B=wheel(Bps),a=A.period,b=B.period;
 function inv(x,n){let p=n,q=x%n,u=0,v=1;while(q){const k=Math.floor(p/q);[p,q]=[q,p-k*q];[u,v]=[v,u-k*v];}if(p!==1)throw Error("inverse");return (u%n+n)%n;}
 const mi=inv(a,b);function mul(x,y){const m=32768,hi=Math.floor(y/m),lo=y-hi*m,term=x*hi,first=x*lo;if(!Number.isSafeInteger(term)||!Number.isSafeInteger(first+b*m))throw Error('unsafe product');return (first+(term%b)*m)%b;}
 for(let i=0;i<B.entries.length;i++)B.entries[i]=mul(B.entries[i],mi);B.entries.sort();
 const filters=[];for(let i=0;i<remainder.length;i+=3){const ps=remainder.slice(i,i+3),m=ps.reduce((x,y)=>x*y,1),t=new Uint8Array(m);t.fill(1);for(const p of ps){const ok=allowed(p);for(let k=0;k<m;k++)if(!ok[k%p])t[k]=0;}filters.push({m,t});}
 function lb(arr,x){let l=0,h=arr.length;while(l<h){const mid=(l+h)>>>1;if(arr[mid]<x)l=mid+1;else h=mid;}return l;}
 function range(start,end,allowedRanges){const limits=allowedRanges.map(([l,h])=>[Number(l),Number(h)]),lo=limits[0][0],hi=limits.at(-1)[1];if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||hi>=2**53||end>A.entries.length)throw Error("range");const after=filters.map(()=>0),rows=[];let merged=0,outside=0;
  for(let i=start;i<end;i++){const u=A.entries[i];if(u>hi)continue;const L=u>=lo?0:Math.floor((lo-u+a-1)/a),H=Math.floor((hi-u)/a);if(L>H)continue;
   const d=mul(u,mi),left=L+d,right=H+d;for(let phase=Math.floor(left/b)*b;phase<=right;phase+=b){const l=Math.max(0,left-phase),h=Math.min(b,right-phase+1);
    const first=lb(B.entries,l),last=lb(B.entries,h);merged+=last-first;
    for(let k=first;k<last;k++){const n=u+a*(B.entries[k]+phase-d);if(n<lo||n>hi)throw Error("CRT endpoint");let t=0;while(t<filters.length&&filters[t].t[n%filters[t].m])after[t++]++;if(t!==filters.length)continue;if(!limits.some(([l,h])=>l<=n&&n<=h)){outside++;continue;}
     const r=13313n+39936n*BigInt(n),rem=C%r;if(rem===0n)throw Error("genuine residual divisor "+r);rows.push([String(n),String(r),String(rem)]);}
   }
  }return {start,end,merged,after,outside,rows};
 }
 return {range,A:a,B:b,aEntries:A.entries.length,bEntries:B.entries.length,filters:filters.map(z=>z.m)};
}
const engine=exceptionalCrt(),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f))),missing=read("exceptional-26626.json").missing;
if(require.main===module){const name=process.argv[2];if(!name)throw Error("expected a sector filename");const z=read(name);assert.deepEqual(engine.range(z.start,z.end,missing),z);console.log("Verified",z.start,z.end,z.rows.length);}
module.exports={exceptionalCrt};
