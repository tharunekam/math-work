"use strict";
const ratios=[1,1,-1,1,-1,1,-1,-1];
function denominator(){let a=[1];for(let w=2;w<=9;w++){const b=Array(a.length+w).fill(0);for(let j=0;j<a.length;j++){b[j]+=a[j];b[j+w]-=ratios[w-2]*a[j];}a=b;}return a;}
function direct(raw){let a=Array.from(raw,c=>c==="+"?1n:-1n);for(let w=2;w<=9;w++)for(let d=w;d<a.length;d++)a[d]+=BigInt(ratios[w-2])*a[d-w];return a;}
function run(){
 const D=denominator(),counts=[1];let front=[{raw:"+",c:[1]}],ends=null,failed=-1,trials=[];
 for(let n=1;n<=100;n++){const next=[],bad=[];for(const t of front){let inner=0;for(let j=1;j<D.length&&j<=n;j++)inner+=D[j]*t.c[n-j];for(let a of [-1,1]){let v=a-inner,raw=t.raw+(a===1?"+":"-"),out=direct(raw);if(BigInt(v)!==out[n]||out.slice(0,n).some((z,i)=>Number(z)!==t.c[i]))throw Error("independent convolution mismatch");if(Math.abs(v)<=1)next.push({raw,c:[...t.c,v]});else bad.push(v);}}
 counts.push(next.length);if(!next.length){ends=front;failed=n;trials=bad;break;}front=next;}
 if(failed<0)throw Error("no exhaustion");
 return{ratios,first_impossible_unshifted_degree:failed,last_flat_unshifted_degree:failed-1,
 exact_prefix_counts:counts,last_first_row:ends.map(t=>t.raw),last_products:ends.map(t=>t.c),
 failing_next_coefficients:trials};
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={run};