"use strict";
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function frac(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
function add(a,b){return frac(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);}
function mul(a,b){return frac(a[0]*b[0],a[1]*b[1]);}
function same(a,b){return a[0]*b[1]===b[0]*a[1];}
function check(ok){if(!ok)throw Error("failed exact check");}
const p=[5,7,11,13,17,19,23,29,31,37],n=p.length;
const bits=m=>p.map((v,i)=>i).filter(i=>(m&(1<<i))!==0);
const a=p.map((v,i)=>BigInt(i%4));
function weight(pr,m){return pr.reduce((w,v,i)=>(m&(1<<i))?w:w*BigInt(v-1),1n);}
function ratio(pr,m,limit=Infinity){let x=[1n,1n];pr.forEach((v,i)=>{if(v<=limit&&(m&(1<<i)))x=mul(x,[BigInt(v-1),BigInt(v)]);});return x;}
function priority(m,i){let poly=[1n];for(const j of bits(m)){if(i===j)continue;const next=Array(poly.length+1).fill(0n);for(let k=0;k<poly.length;k++){next[k]+=3n*poly[k];next[k+1]-=a[j]*poly[k];}poly=next;}
let acc=[0n,1n];for(let k=0;k<poly.length;k++)acc=add(acc,frac(poly[k],BigInt(k+1)));
return mul(acc,frac(a[i],3n**BigInt(bits(m).length)));}
function directColor(m){const out=Array.from({length:n},()=>[0n,1n]),bs=bits(m);
for(let t=m;t;t=(t-1)&m){let w=1n;const selected=bits(t);for(const j of bs)w*=(t&(1<<j))?a[j]:3n-a[j];if(w===0n)continue;
const y=frac(w,BigInt(selected.length)*3n**BigInt(bs.length));for(const i of selected)out[i]=add(out[i],y);}
return out;}
function slot(r){const y=60n*r[0]-45n*r[1];return y< -2n*r[1]||y>=2n*r[1]?-1:Number((y+2n*r[1])/r[1]);}
const direct=new Map(),palm=new Map();function put(map,key,y){map.set(key,add(map.get(key)||[0n,1n],y));}
let priorityChecks=0,fibers=0,windowMasks=0;
for(let m=0;m<1<<n;m++){const d=directColor(m),s=slot(ratio(p,m));if(s>=0)windowMasks++;let total=[0n,1n],absent=[1n,1n];for(const j of bits(m))absent=mul(absent,frac(3n-a[j],3n));
for(const i of bits(m)){check(same(d[i],priority(m,i)));priorityChecks++;total=add(total,d[i]);if(s>=0)put(direct,((m^(1<<i))*4+s),mul(d[i],[weight(p,m),1n]));}
check(same(add(total,absent),[1n,1n]));}
for(let m=0;m<1<<n;m++){const r=ratio(p,m);for(let i=0;i<n;i++)if(!(m&(1<<i))){const y=mul(r,[BigInt(p[i]-1),BigInt(p[i])]);const s=slot(y);if(s<0)continue;const child=m|(1<<i);
const charge=mul(frac(weight(p,m),BigInt(p[i]-1)),priority(child,i));put(palm,m*4+s,charge);fibers++;}}
for(const k of new Set([...direct.keys(),...palm.keys()]))check(same(direct.get(k)||[0n,1n],palm.get(k)||[0n,1n]));
const pr=[3,101,103,107,109,113,127,131,137,5003,5009];
const r0=[200n,303n];function near(r,num,den){const w=r[0]*r0[1]-r[1]*r0[0];return (w<0n?-w:w)*BigInt(den)<=BigInt(num)*r[1]*r0[1];}
let aligned=0,edges=0,distinctOut=new Set();
for(let m=0;m<1<<pr.length;m++){if(!near(ratio(pr,m),1,900))continue;
for(let i=1;i<=4;i++){if(!(m&(1<<i))||!near(ratio(pr,m,pr[i]),1,1800))continue;aligned++;check(pr.every((v,j)=>v<=pr[i]||v>150||!(m&(1<<j))));
let outgoing=0;for(let j=i+1;j<pr.length;j++){if(900*(pr[j]-pr[i])>pr[i]**2)continue;check(!(m&(1<<j)));const out=(m^(1<<i))|(1<<j);check(pr.every((v,k)=>v<=pr[j]||v>150||!(out&(1<<k))));check(near(ratio(pr,out),3,900));
check(weight(pr,m)*BigInt(pr[i]-1)===weight(pr,out)*BigInt(pr[j]-1));edges++;outgoing++;distinctOut.add(out);}check(outgoing>0);}}
check(aligned>0&&edges>0);
console.log(JSON.stringify({primeAlphabet:n,masks:1<<n,individualPriorityIdentities:priorityChecks,windowMasks,deletedMaskWindowContributions:fibers,resolvedRetainedMaskWindowBins:direct.size,closePrefixInputs:aligned,closePrefixReplacementEdges:edges,distinctReplacementMasks:distinctOut.size,exact:true},null,2));
