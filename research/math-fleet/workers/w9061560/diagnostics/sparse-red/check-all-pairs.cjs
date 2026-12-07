"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
function makeLiteralSparseBlue(){
 const M=(1n<<218n)-1n;
 function dot(i){return 1n<<BigInt(i);}
 function scatter(f,xs){return xs.reduceRight((m,x)=>dot(f(x))|m,0n);}
 function forced(r,b){
  const xs=[];let bits=r;
  for(let k=0;k<218&&bits;k++){let t=bits&(bits-1n),x=(bits-t).toString(2).length-1;if(x<218&&((r>>BigInt(x))&1n))xs.push(x);bits=t;}
  const rev=scatter(x=>217-x,xs),dil=scatter(x=>2*x,xs),even=scatter(x=>x>>1,xs.filter(x=>x%2===0)),odd=scatter(x=>x>>1,xs.filter(x=>x%2===1));
  for(const x of xs){const reflect=2*x<217?rev>>BigInt(217-2*x):rev<<BigInt(2*x-217);const mid=x%2===0?even<<BigInt(x>>1):odd<<BigInt((x>>1)+1);
   const m=reflect|(dil>>BigInt(x))|mid,q=BigInt(x+1);b|=(m&(dot(x)-1n))|((m>>q)<<q);}
  return b&M;}
 return {forced};
}
const {forced}=makeLiteralSparseBlue();let count=0, coords=0,counts=[0,0,0,0];const sh=crypto.createHash("sha256");for(let i=0;i<218;i++)for(let j=i+1;j<218;j++){let mask=0n;const pt=x=>1n<<BigInt(x);const options=[2*i-j,2*j-i,...((i+j)%2?[]:[(i+j)/2])].filter(x=>0<=x&&x<218);for(const x of options)mask|=pt(x);const got=forced(pt(i)|pt(j),0n);if(got!==mask)throw Error("Wrong forced set "+[i,j]);counts[options.length]++;count++;coords+=options.length;sh.update(got.toString(16)+"\n");}const digest=sh.digest("hex");if(count!==23653||coords!==35316||digest!=="3f6c2e34885a47a9cb4534778ca2685fe294fef09668b20c2bd0961196bc6b2f")throw Error("Pair inventory changed");console.log(JSON.stringify({pairs:count,boolean_comparisons:218*count,completion_coordinates:coords,distribution:counts,sha256:digest}));
