"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function orbitMinimizers(b,width){
 const M=1n<<BigInt(width),mask=M-1n,w=M*4n,wm=w-1n,s=BigInt(b),x0=s%w,low=Array(width+1).fill(M),at=new Array(width+1).fill(-1),words=[];let x=x0,k=(s+3n)/4n%M;
 for(let v=0;v<=width+16;v++){
   if((x+3n)/4n!==k)throw Error('independent residue iteration at '+v);
   const word=(-k)&mask;words.push(word);for(let m=1;m<=width;m++){let a=BigInt.asUintN(m,word);if(a<low[m]){low[m]=a;at[m]=v}}
   if(k===1n){if(x!==1n)throw Error('wrong fixed point');break}
   x=x*x&wm;k=(4n*k*k-6n*k+3n)&mask;if(v===width+16)throw Error('no fixed point');
 }
 low[0]=1n;at[0]=0;for(let m=1;m<=width;m++)if(low[m]<low[m-1]||low[m]%2n!==1n||BigInt.asUintN(m,words[at[m]])!==low[m])throw Error('bad minimum');
 return {base:String(b),width,orbit:words.length,at,low:low.map(String)};
}
function jointWordBound(S,F,P){
 const T=BigInt(S);let j=P.length-1,max=0,at=[0,0];if(F.at(-1)<=T||P.at(-1)<=T)throw Error('word width too small');
 for(let i=0;i<F.length&&F[i]<=T;i++){while(j>=0&&F[i]*P[j]>T)j--;if(i+j>max){max=i+j;at=[i,j]}}
 return {sum:max,at};
}
const read=s=>JSON.parse(fs.readFileSync(path.join(__dirname,s),"utf8"));
if(require.main===module) for(const stem of ["F","P"]){const w=read("orbit-minimum-"+stem+".json"),r=orbitMinimizers(w.base,w.width);delete r.low;assert.deepEqual(r,w);console.log(stem,w.orbit,w.width);}
module.exports={orbitMinimizers,jointWordBound};
