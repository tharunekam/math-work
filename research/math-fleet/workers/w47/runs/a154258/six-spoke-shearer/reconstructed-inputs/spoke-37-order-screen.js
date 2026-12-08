"use strict";
function luc(n){const bits=n.toString(2);let a=2n,b=1n,sign=1n;for(const c of bits){const x=a*b-sign;if(c==="0"){a=a*a-2n*sign;b=x;sign=1n;}else{a=x;b=b*b+2n*sign;sign=-1n;}}return a;}
function periodInteger(primes){let a=1n,b=1n;for(let m=0;m<2**primes.length;m++){let d=1,missing=0;for(let i=0;i<primes.length;i++)if(m&1<<i)d*=primes[i];else missing++;if(missing%2)b*=luc(d);else a*=luc(d);}if(a%b)throw Error("cyclotomic division");return a/b;}
function exactPrimeSieve(limit){const arr=new Uint8Array(limit+1);for(let i=2;i*i<=limit;i++)if(!arr[i])for(let t=i*i;t<=limit;t+=i)arr[t]=1;return Array.from({length:limit-1},(_,i)=>i+2).filter(i=>!arr[i]);}
function pairOrderCensus(P,q,bound){const base=exactPrimeSieve(Math.ceil(Math.sqrt(2*bound*3*q*Math.max(...P)+1)));const rows=[];for(const core of [1,...P])for(const mode of [1,3]){
 const qs=[...(mode===3?[3]:[]),...(core===1?[]:[core]),q],ord=qs.reduce((a,b)=>a*b,1),J=periodInteger(qs);let N=J;const hits=[],exceptions=[];
 for(const p of qs){let e=0;while(N%BigInt(p)===0n){e++;N/=BigInt(p);}if(e)exceptions.push([p,e]);}
 for(let k=1;k<=bound;k++){const p=2*k*ord+1;if((p%5!==1&&p%5!==4)||N%BigInt(p)!==0n)continue;if(base.some(l=>l*l<=p&&p%l===0))continue;
   let e=0;while(N%BigInt(p)===0n){e++;N/=BigInt(p);}hits.push([p,e]);}
 const next=BigInt(2*(bound+1)*ord+1);let still=1n,cap=0;while(still*next<=N){still*=next;cap++;}
 const restored=[...exceptions,...hits].reduce((z,[p,e])=>z*BigInt(p)**BigInt(e),N);
 if(restored!==J)throw Error("factor reconstruction");
 rows.push({core,mode,order:ord,primitive_integer:J.toString(),exceptional_index_factors:exceptions,
   found:hits,residual:N.toString(),unexamined_cap:cap,total_cap:hits.length+cap});
 }return rows;}
module.exports={pairOrderCensus};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),q=pairOrderCensus([7,11,13,17,19,23,29,31],37,100000),expected=JSON.parse(fs.readFileSync(path.join(__dirname,"spoke-37-order-ceilings.json"),"utf8"));if(JSON.stringify(q)!==JSON.stringify(expected))throw Error("order census");console.log(q.length,"exact cyclotomic factor reconstructions");}
