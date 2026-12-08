'use strict';
const {int,plus,minus,frac}=require('./six-higher-model-nine-real-census.js'),{ck}=require('./six-higher-model-one-real-intervals.js');
const maps=new Map(),fac=[1n];function fact(n){while(fac.length<=n)fac.push(BigInt(fac.length)*fac.at(-1));return fac[n];}const bin=(n,k)=>k<0||k>n?0n:fact(n)/(fact(k)*fact(n-k));
function conversion(d,k){const name=d+','+k;if(maps.has(name))return maps.get(name);const n=2*d,A=Array.from({length:n+1},()=>Array.from({length:d+1},()=>[0n,0n]));for(let j=0;j<=d;j++)for(let h=0;h<=2*j;h++)for(let e=0;e<=d-j;e++){const t=h+2*e,phase=(h+k*j)%4,c=bin(2*j,h)*bin(d-j,e)*(phase<2?1n:-1n);for(let i=t;i<=n;i++)A[i][j][phase%2]+=bin(i,t)*fact(t)*fact(n-t)*c;}maps.set(name,A);return A;}
function bernstein(q,k){const A=conversion(q.length-1,k);return A.map(row=>{let x=int(0),y=int(0);for(let j=0;j<q.length;j++){const [a,b]=row[j],[r,s]=q[j];if(a){x=plus(x,ck(a,r));y=plus(y,ck(a,s));}if(b){x=minus(x,ck(b,s));y=plus(y,ck(b,r));}}return [x,y];});}
function split(P){const left=[],right=[];let row=P;while(row.length){left.push(row[0]);right.unshift(row.at(-1));row=row.slice(1).map((z,i)=>z.map((q,k)=>frac(plus(q,row[i][k]),2n)));}return [left,right];}
const excludes=P=>[0,1].some(k=>P.every(z=>z[k][0]>0n)||P.every(z=>z[k][1]<0n));
module.exports={bernstein,split,excludes};