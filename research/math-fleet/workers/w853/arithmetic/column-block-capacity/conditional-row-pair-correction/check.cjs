'use strict';
function improvedTest(n) {
 const BITS=10n**12n, steps=96;const b=Array.from({length:n},(_,i)=>i),cache=new Map;
 function per(R,C){if(!R)return 1n;const k=R*2**n+C;if(cache.has(k))return cache.get(k);const r=R&-R,i=31-Math.clz32(r);let v=0n;for(let z=C;z;z&=z-1){const c=z&-z,j=31-Math.clz32(c);v+=BigInt(Math.abs(i-j))*per(R^r,C^c)}cache.set(k,v);return v}
 function logs(a,b){if(a===b)return 0n;const pos=a>b,p=BigInt(Math.abs(a-b)),q=BigInt(a+b);let nu=p,de=q,sum=0n;for(let i=0;i<steps;i++){sum+=2n*BITS*nu/(de*BigInt(2*i+1));nu*=p*p;de*=q*q}const tailNumer=2n*BITS*nu*q*q,tailDen=de*BigInt(2*steps+1)*(q*q-p*p),ceil=(tailNumer+tailDen-1n)/tailDen;return pos?sum:-sum-BigInt(steps)-ceil}
 const mask=2**n-1,P=per(mask,mask),ww=b.map(()=>0n),bb=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)ww[Math.abs(i-j)]+=BigInt(Math.abs(i-j))*per(mask^(1<<i),mask^(1<<j));if(ww.reduce((a,x)=>a+x,0n)!==BigInt(n)*P)throw Error('Euler');
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let a=0;a<n;a++)for(let c=a+1;c<n;c++){const k=[Math.abs(i-a),Math.abs(j-c),Math.abs(i-c),Math.abs(j-a)];if(k.includes(0))continue;const u=BigInt(k[0]*k[1]),v=BigInt(k[2]*k[3]),M=per(mask^(1<<i)^(1<<j),mask^(1<<a)^(1<<c));bb.push({i,j,k,u,v,M})}
 const lw=Array.from({length:n},(_,a)=>Array.from({length:n},(_,b)=>a&&b?logs(a,b):0n));
 let plain=0,gained=0,remaining=0,sample=null,worst=null,identity=0;
 function visit(f,rest){if(rest.length){for(const d of rest)visit([...f,d],rest.filter(x=>d!==x));return}
 if(f.every((v,i)=>v===i)){identity++;return}const base=ww.reduce((s,w,i)=>s+w*lw[f[i]][i],0n);if(base>0n){plain++;return}const edges=b.map(()=>b.map(()=>0n));for(const {i,j,k,u,v,M}of bb){const x=BigInt(f[k[0]]*f[k[1]]),y=BigInt(f[k[2]]*f[k[3]]);edges[i][j]+=2n*M*(u*y-v*x)**2n*BITS/((u+v)*(x+y)**2n)}
 const match=new Map;function best(s){if(!s)return 0n;if(match.has(s))return match.get(s);let r=s&-s,i=31-Math.clz32(r),opts=s^r,max=best(opts);for(let z=opts;z;z&=z-1){let e=z&-z,j=31-Math.clz32(e),v=edges[i][j]+best(opts^e);if(v>max)max=v}match.set(s,max);return max}
 const gain=best(mask),combined=base+gain;if(combined>0n){gained++;if(!sample)sample={f,base:String(base),rationalCorrection:String(gain),combined:String(combined)}}else{remaining++;if(!worst||combined<BigInt(worst.combined))worst={f,combined:String(combined)}}}
 visit([0],b.slice(1));return {n,scale:String(BITS),reference:String(P),identity,plain,gained,remaining,sample,worst};
}
const rows=require('./control-orders.json').orders;
for (const r of rows)require('node:assert/strict').deepEqual(improvedTest(r.n),r);
console.log(JSON.stringify(rows.map(({n,plain,gained,remaining})=>({n,plain,gained,remaining}))));
