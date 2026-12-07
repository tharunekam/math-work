"use strict";
function audit(){
const choose=(n,k)=>{let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return Math.round(a)};
const cache=new Map();const pairs=n=>{if(!cache.has(n)){let r=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)r.push([BigInt(i),BigInt(j),1n<<BigInt(r.length)]);cache.set(n,r)}return cache.get(n)};
const C=d=>3*choose(d,3)+2*choose(d,4);
function rank(rows){const p=new Map();for(let x of rows){while(x){const i=x.toString(2).length-1;if(p.has(i))x^=p.get(i);else{p.set(i,x);break}}}return p.size}
function span(b){let a=[0n];for(let x of b)a=a.concat(a.map(y=>y^x));return a}
function wedge(a,b,n){let w=0n;for(let [s,t,k] of pairs(n)){if((((a>>s)&1n)*((b>>t)&1n))^(((a>>t)&1n)*((b>>s)&1n)))w|=k}return w}
let counts={shapeRanks:0,tetrahedronRows:0,jointRanks:0,extensionSystems:0,extensionPoints:0,extensionZeros:0};
let seed=0x12345678;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
const rndBasis=(m,d)=>{let a=[];while(a.length<d){let x=BigInt((rng()>>>16)%(1<<m));if(rank([...a,x])>a.length)a.push(x)}return a};
const parity=x=>{let a=0;while(x){x&=x-1n;a^=1}return a};
function conditions(b,m){const d=b.length,z=(i,j)=>wedge(b[i],b[j],m),P=(i,j,k,l)=>wedge(z(i,j),z(k,l),choose(m,2));let R=[];for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)for(let k=j+1;k<d;k++){R.push(P(i,j,i,k),P(i,j,j,k),P(i,k,j,k));for(let l=k+1;l<d;l++)R.push(P(i,j,k,l)^P(i,k,j,l),P(i,j,k,l)^P(i,l,j,k));}return R}
function S(a,b,c,m){let p=wedge(a,b,m),q=wedge(a,c,m),r=wedge(b,c,m),N=choose(m,2);return wedge(p,q,N)^wedge(p,r,N)^wedge(q,r,N)}
const assert=(x,s)=>{if(!x)throw Error(s)};
for(let m=2;m<=5;m++)for(let d=1;d<=m;d++)for(let it=0;it<4;it++){let b=rndBasis(m,d),v=span(b),R=conditions(b,m),T=[];for(let i=1;i<v.length;i++)for(let j=i+1;j<v.length;j++)for(let k=j+1;k<v.length;k++){T.push(S(v[i],v[j],v[k],m));counts.tetrahedronRows++}assert(rank(R)===C(d)&&rank(T)===C(d)&&rank([...R,...T])===C(d),"tetrahedral rank");counts.shapeRanks++;}
for(let m=2;m<=6;m++)for(let d=1;d<=m;d++)for(let it=0;it<20;it++){let a=rndBasis(m,d),b=rndBasis(m,d),h=2*d-rank([...a,...b]);assert(rank([...conditions(a,m),...conditions(b,m)])===2*C(d)-C(h),"joint rank");counts.jointRanks++;}
for(let m of [7,8,9])for(let it=0;it<15;it++){const d=2,a=[1n,2n],N=choose(choose(m,2),2);let B=0n;for(let i=0;i<N;i++)if((rng()>>>24)&1)B|=1n<<BigInt(i);let zeros=0;for(let i=0;i<(1<<(m-d));i++){const x=BigInt(i<<d),R=conditions([...a,x],m);let ok=R.every(row=>!parity(row&B));if(ok)zeros++;counts.extensionPoints++;}assert(zeros>=2&&zeros%2===0,"extension parity");counts.extensionSystems++;counts.extensionZeros+=zeros;}
return counts;
}
console.log(JSON.stringify(audit()));
