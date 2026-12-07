import { taggedBall } from "./borel-chart-kernel.mjs";
function directPrefix(n,M) {
 if(n**4*(M+1)>=2**53)throw Error("packing overflow");
 const enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d,mod=v=>(v%n+n)%n,can=(a,b,c,d)=>Math.min(enc(a,b,c,d),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 let count=0;taggedBall(M,()=>count++);const codes=new Float64Array(count);let at=0;
 taggedBall(M,(a,b,c,d,h)=>{codes[at++]=can(mod(a),mod(b),mod(c),mod(d))*(M+1)+h;});
 codes.sort();const hist=Array(M+1).fill(0),pure=Array(n).fill(-1),rot=Array(n).fill(-1);let last=-1,wanted=new Map;
 for(let k=0;k<n;k++){wanted.set(can(1,k,0,1),[pure,k]);wanted.set(can(0,n-1,1,k),[rot,k]);}
 for(const code of codes){const key=Math.floor(code/(M+1));if(key===last)continue;last=key;const h=code-key*(M+1);hist[h]++;const t=wanted.get(key);if(t)t[0][t[1]]=h;}
 const signed=hist.map(v=>2*v);for(let k=0;k<n;k++){if(pure[k]>=0)signed[pure[k]]--;if(rot[k]>=0&&rot[k]<M)signed[rot[k]+1]++;}
 return {n,M,integralBall:count,projective:hist,signed,pure:pure.flatMap((h,k)=>h>=0?[[k,h]]:[]),rotated:rot.flatMap((h,k)=>h>=0?[[k,h]]:[])};
}
function signedPrefix(n,M) {
 const enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d,origin=enc(1,0,0,1),seen=new Set([origin]);let shell=[origin];const signed=[1];
 for(let h=1;h<=M;h++){const next=[];for(let z of shell){const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n;
  for(const k of [enc(a,(b+a)%n,c,(d+c)%n),enc(a,(b-a+n)%n,c,(d-c+n)%n),enc(b,(n-a)%n,d,(n-c)%n),enc((n-b)%n,a,(n-d)%n,c)])if(!seen.has(k)){seen.add(k);next.push(k);}
 }shell=next;signed.push(next.length);}
 return signed;
}
const p=directPrefix(2048,29),s=signedPrefix(2048,19);if(s.some((v,i)=>v!==p.signed[i]))throw Error("physical prefix");console.log(JSON.stringify({...p,directSigned:s}));
