"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
function outsiderChains(bits){
 const cutoff=(1n<<BigInt(bits))-1n, r0=22169901989008385n;
 if((cutoff+1n)/r0>=446n)throw Error("the power-of-two multiplier proof needs a new analysis");
 const prime=[];for(let t=2;t<=251;t++)if(prime.every(p=>t%p))prime.push(t);
 function extend(A,B,word,prefix,all){const val=BigInt(A)*r0-BigInt(B);if(val>=cutoff)return;
  const line=[...prefix,{A,B,word}];all.push(line);
  for(let j=2;BigInt(j)*val-1n<cutoff;j*=4)extend(j*A,j*B+1,word.concat(Math.log2(j)),line,all);
 }
 const options=[];for(let a=2;;a+=2){const A=2**a;if(BigInt(A)*r0-1n>=cutoff)break;const paths=[[]];extend(A,1,[a],[],paths);options.push(paths)}
 let combinations=0,consistent=0,rawMax=0,max=0,attaining=null;const obstructions={};
 function walk(i,F,chosen){if(i<options.length){for(const line of options[i])walk(i+1,[...F,...line],[...chosen,line.map(x=>x.word)]);return}
  combinations++;rawMax=Math.max(rawMax,F.length);
  const residues={};
  for(const l of prime){let a=[];
   for(let v=1;v<l;v++){if(39936%l===0&&v!==13313%l)continue;if(F.every(x=>(x.A*v-x.B)%l!==0))a.push(v)}
   if(a.length===0){obstructions[l]=(obstructions[l]||0)+1;return}
   if(l<=19)residues[l]=a;
  }
  consistent++;if(F.length>max){max=F.length;attaining={chains:chosen,residues}}
 }
 walk(0,[],[]);return {bits,cutoff:String(cutoff),lowerRInclusive:String(r0),roots:options.length,options:options.map(v=>v.length),combinations,consistent,rawMax,max,obstructions,attaining,consequenceAtLeast:12-max};
}
if(require.main===module){const actual=Array.from({length:11},(_,i)=>outsiderChains(53+i));assert.deepEqual(actual,JSON.parse(fs.readFileSync(path.join(__dirname,"outsider-words.json"),"utf8")));console.log(actual.map(x=>[x.bits,x.max]));}
module.exports={outsiderChains};
