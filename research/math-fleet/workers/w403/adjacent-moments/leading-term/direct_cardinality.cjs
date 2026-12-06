'use strict';
// Replay all prefix decisions with unrestricted exact integer moments.
// This alternative has no fixed-point approximation or truncation of degrees.
function censusCase(s,t,M,diff,budget,carry=null){
const fac=[1n];for(let i=1;i<=Math.max(s,t)+5;i++)fac[i]=fac[i-1]*BigInt(i);
const rise=new Map();function moment(d,row){let a=rise.get(d);if(!a){a=[1n];rise.set(d,a)}while(a.length<row.length)a.push(a.at(-1)*BigInt(d+a.length-1));let v=0n;for(let i=0;i<row.length;i++)v+=row[i]*a[i];return v}
const add=(a,i)=>{let b=[1n];for(let j=1;j<a.length;j++)b.push(a[j]+(a[j-1]<<BigInt(i)));b.push(a.at(-1)<<BigInt(i));return b};
function reconstruct(E){let a=[1n];for(let i of E)a=add(a,i);return a}
const sum=a=>a.reduce((s,v)=>s+v,0);
function v2(v){if(v<0n)v=-v;return (v&-v).toString(2).length-1}
const m=Math.log2(M);let pending=carry?carry.pending.map(([S,T,j])=>[S,T,j,reconstruct(S),reconstruct(T)]):[[[m],[m],m,[1n,BigInt(M)],[1n,BigInt(M)]]];let visited=carry?.visited||0,max=carry?.max||0,open=carry?.open||[],hits=carry?.hits||[],count=0;
function complete(fixed,d,row,E,limit,last){let y=moment(d,row);while(y<fixed&&E.length<limit){let e=v2(fixed-y);if(e<=last)return null;row=add(row,e);E=[...E,e];last=e;y=moment(d,row)}return y===fixed&&E.length===limit?E:null}
while(pending.length&&count<budget){let [S,T,j,A,B]=pending.pop();visited++;count++;max=Math.max(max,j);let r=s-S.length,q=t-T.length;
if(!r||!q){const x=moment(1,A),y=moment(3,B);if(!r){const extra=complete(x,3,B,T,t,j);if(extra&&sum(S)-sum(extra)===diff)hits.push([S,extra])}else{const extra=complete(y,1,A,S,s,j);if(extra&&sum(extra)-sum(T)===diff)hits.push([extra,T])}continue}
let a=fac[r]*moment(1+r,A),b=fac[q+2]*moment(3+q,B);let a1=fac[r-1]*moment(r,A),b1=fac[q+1]*moment(q+2,B);
// Unnormalized moment divided by all dyadic factors: the ordinary side has an additional factor 2 since (3)_n=(n+2)!/2.
let k=diff+sum(T)-sum(S)+1;const as=BigInt(Math.max(k,0)),bs=BigInt(Math.max(-k,0));
const width=(1n<<BigInt(j+2))-1n,loL=a<<as,loR=b<<bs;
if(((a*width+4n*a1)<<as)<loR*width || ((b*width+4n*b1)<<bs)<loL*width)continue;
const x=moment(1,A),y=moment(3,B);if(x===y){open.push([S,T]);continue}
const e=v2(x-y);if(e<=j)continue;
pending.push([[...S,e],T,e,add(A,e),B],[S,[...T,e],e,A,add(B,e)]);
for(let k=j+1;k<e;k++)pending.push([[...S,k],[...T,k],k,add(A,k),add(B,k)]);
}
return {visited,max,open,hits,pending:pending.map(([s,t,j])=>[s,t,j])}}

module.exports = {censusCase};

if (require.main === module) {
  const fs=require('node:fs');
  const assert=require('node:assert/strict');
  const maximum=Number(process.argv[2]||301);
  const data=JSON.parse(fs.readFileSync(__dirname+'/fixed-cardinality-'+maximum+'.json','utf8'));
  let total=0,largest=0;
  for(const [s,t,minimum,difference] of data.rows){
    let state=null;
    do {state=censusCase(s,t,minimum,difference,12000,state);} while(state.pending.length);
    assert.equal(state.open.length,0);assert.equal(state.hits.length,0);
    total+=state.visited;largest=Math.max(largest,state.max);
  }
  console.log(JSON.stringify({maximum,cases:data.rows.length,total,largest}));
}
