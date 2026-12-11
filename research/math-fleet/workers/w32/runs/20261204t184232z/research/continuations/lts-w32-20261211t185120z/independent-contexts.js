'use strict';
function experiment(){
const G=(x,y=0)=>[BigInt(x),BigInt(y)], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], conj=([a,b])=>[a,-b], N=([a,b])=>a*a+b*b, scale=([a,b],k)=>[a*k,b*k], pow=(z,e)=>{let r=G(1);for(let i=0;i<e;i++)r=mul(r,z);return r}, prod=xs=>xs.reduce(mul,G(1)), gcd=(a,b)=>b?gcd(b,a%b):a, parity=x=>{let s=0;while(x){s^=x&1;x>>=1}return s}, val=(a,p)=>{let e=0;while(a&&a%p===0n){e++;a/=p}return e}, assert=(b,m)=>{if(!b)throw Error(m)}, key=z=>z.join(",");
const pairs=[[[3,2],[1,2]],[[6,1],[5,2]],[[6,5],[7,2]],[[9,4],[8,5]]].map(r=>r.map(z=>G(...z)));
let all=[];
for(const [L,g,m] of [[3,1,2],[4,1,5],[3,2,2],[2,2,3],[3,3,1],[2,3,2]]){
let ctx=pairs.slice(0,g),used=ctx.flat().map(N).reduce((a,b)=>a*b,1n),rows=[];
for(let b=2;rows.length<L;b+=2){let P=G(1,b),V=G(1,-3*b),p=N(P),q=N(V);if(gcd(p*q,used)!==1n||gcd(p,q)!==1n)continue;rows.push([P,V]);used*=p*q}
let counts=[[]];for(let j=0;j<g;j++)counts=counts.flatMap(c=>Array.from({length:(m+1)**2},(_,i)=>[...c,[Math.floor(i/(m+1)),i%(m+1)]]));
const C=c=>prod(c.map(([k,l],j)=>{let [U,W]=ctx[j];return prod([pow(U,m+l),pow(conj(U),2*m-k),pow(W,2*m-l),pow(conj(W),m+k)])}));
let cpoints=counts.map(c=>({c,z:C(c)}));
for(let control of [false,true]){
let F=rows.map(([P,V],i)=>{if(control&&i%2===0)V=conj(V);return [scale(V,N(P)),scale(P,N(V))]});
let A=[],B=[],mapA=new Map(),mapB=new Map();
for(let w=0;w<2**L;w++){let z=prod(F.map((r,i)=>r[(w>>i)&1]));for(let h=0;h<counts.length;h++){let t={w,h,z:mul(z,cpoints[h].z)};let dst=parity(w)?B:A, map=parity(w)?mapB:mapA;dst.push(t);map.set(w+":"+h,t)}}
assert(new Set([...A.map(a=>key(a.z)),...B.map(b=>key(scale(b.z,-1n)))]).size===A.length+B.length,"disjoint");
let labels=new Set(),selected=new Set(),fib=new Map(),anchor=new Set(),n=A.length,gg=0n,rad=0n,minPin=n;
for(let a of A){let pin=new Set();rad=rad>N(a.z)?rad:N(a.z);for(let b of B){let d=N(add(a.z,b.z));assert(d>0n,"positive");labels.add(d);pin.add(d);gg=gcd(gg,d);if(a.h===b.h&&((a.w^b.w)&((a.w^b.w)-1))===0){selected.add(d);fib.set(d,(fib.get(d)||0)+1)}}minPin=Math.min(minPin,pin.size)}
for(let b of B)rad=rad>N(b.z)?rad:N(b.z);
let anchorEdges=0,valChecks=0;for(let b of B){if((b.w&1)!==1||!counts[b.h].every(([k,l])=>k>0&&l>0))continue;let a=mapA.get((b.w^1)+":0");let d=N(add(a.z,b.z));anchorEdges++;anchor.add(d);for(let j=0;j<g;j++){let [k,l]=counts[b.h][j], [U,W]=ctx[j];assert(val(d,N(U))===3*m-k,"p decoder");assert(val(d,N(W))===3*m-l,"q decoder");valChecks+=2}}
assert(anchor.size===anchorEdges,"corner anchor injective");
if(!control)assert(selected.size===(2**L-1)*(2*m+1)**g,"selected count");
all.push({L,g,m,control,n,K:labels.size,selected:selected.size,selectedEdges:[...fib.values()].reduce((a,b)=>a+b,0),maxSelectedFiber:Math.max(...fib.values()),anchor:anchor.size,anchorEdges,valChecks,minPin,gcd:String(gg),radiusSquared:String(rad),rows:rows.map(r=>r.map(z=>z.map(String))),contexts:ctx.map(r=>r.map(z=>z.map(String)))})
}}
return all;
}
console.log(JSON.stringify(experiment(),null,2));
