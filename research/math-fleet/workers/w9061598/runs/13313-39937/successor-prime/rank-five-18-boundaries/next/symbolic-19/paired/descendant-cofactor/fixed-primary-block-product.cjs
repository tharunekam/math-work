"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const input=JSON.parse(fs.readFileSync(path.join(__dirname,"fixed-primary-ranges.json")));const fixed=(1238926361552897n**8n+1n)/2n;
"use strict";
function progressionProduct(n, a, step, count, block, onBatch = ()=>{}) {
 if (n<3n || !(n&1n) || count<0 || !Number.isSafeInteger(count) || !Number.isSafeInteger(block) || block<2 || (BigInt(block)&(BigInt(block)-1n))!==0n)
   throw Error("positive odd modulus, safe length and power-of-two block required");
 const norm=x=>{x%=n;return x<0n?x+n:x;};
 function inverse(x) {
   let g=n,r=norm(x),u=0n,v=1n;
   while(r){const q=g/r;[g,r]=[r,g-q*r];[u,v]=[v,u-q*v];}
   if(g!==1n)throw Error("non-unit interpolation denominator; gcd="+g);
   return norm(u);
 }
 function invertAll(values) {
   const pre=new Array(values.length);
   let expected=1n;
   for(let i=0;i<values.length;i++){pre[i]=expected;expected=expected*values[i]%n;}
   let acc=inverse(expected);
   for(let i=values.length-1;i>=0;i--){
     const v=pre[i]*acc%n;
     acc=acc*values[i]%n;
     pre[i]=v;
   }
   return pre;
 }
 function convolution(a,b,first,length){
   const width=Math.ceil((2*n.toString(2).length+Math.ceil(Math.log2(Math.min(a.length,b.length)))+1)/4);
   const encode=xs=>{const chunks=new Array(xs.length);for(let i=0;i<xs.length;i++)chunks[xs.length-i-1]=xs[i].toString(16).padStart(width,"0");return BigInt("0x"+chunks.join(""));};
   const product=(encode(a)*encode(b)).toString(16);
   const result=new Array(length);
   for(let j=0;j<length;j++){
     const end=product.length-(first+j)*width;
     result[j]=end<=0?0n:BigInt("0x"+product.slice(Math.max(0,end-width),end))%n;
   }
   return result;
 }
 function stage(y){
   const d=y.length-1,factorials=[1n];
   for(let i=1;i<=d;i++)factorials.push(factorials[i-1]*BigInt(i)%n);
   const invFact=invertAll(factorials),weights=y.map((v,i)=>{let x=v*invFact[i]%n*invFact[d-i]%n;return (d-i)%2?norm(-x):x;});
   return function shift(s,length){
     if(!length)return [];
     const den=Array.from({length:d+length},(_,k)=>norm(s+BigInt(k-d))), invDen=invertAll(den);
     const conv=convolution(weights,invDen,d,length);
     let falling=1n;
     for(let i=0;i<=d;i++)falling=falling*den[i]%n;
     for(let j=0;j<length;j++){
       conv[j]=conv[j]*falling%n;
       if(j+1<length)falling=falling*den[j+d+1]%n*invDen[j]%n;
     }
     return conv;
   };
 }
 const blocks=Math.floor(count/block),tail=count-blocks*block,modStep=norm(step),D=BigInt(block);
 if(!blocks){
   let value=1n,current=norm(a);
   for(let j=0;j<count;j++){value=value*current%n;current=norm(current+modStep);}
   return {residue:String(value),blocks,tail};
 }
 let y=[norm(a),norm(a+step*D)];
 const inverseD=inverse(D);
 for(let d=1;d<block;d*=2){
   const shift=stage(y),first=[...y,...shift(BigInt(d+1),d)];
   const second=shift(BigInt(d)*inverseD%n,2*d+1);
   for(let i=0;i<first.length;i++)first[i]=first[i]*second[i]%n;
   y=first;
 }
 const full=stage(y);
 let value=1n,k=0;
 function consume(xs){for(const x of xs)value=value*x%n;k+=xs.length;onBatch(k,String(value));}
 consume(y.slice(0,Math.min(y.length,blocks)));
 while(k<blocks){const length=Math.min(block,blocks-k);consume(full(BigInt(k),length));}
 let start=norm(a+step*BigInt(count-tail));
 for(let j=0;j<tail;j++){value=value*start%n;start=norm(start+modStep);}
 return {residue:String(value),blocks,tail};
}


const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};function check(i,block){const z=input[i],j=BigInt(z.j),d=BigInt(z.m),a=d*(j*(13313n+39936n*BigInt(z.low))-1n)-1n,step=d*j*39936n;const v=progressionProduct(fixed,a,step,z.count,block),g=gcd(BigInt(v.residue),fixed);return {...z,actualCount:z.count,index:i,block,gcd:String(g),smallerThanFirst:g<a,initial:String(a),step:String(step),...v};}
if(require.main===module){const i=Number(process.argv[2]),block=Number(process.argv[3]||4096);const r=check(i,block);console.log(JSON.stringify(r));if(process.argv[4])assert.deepEqual(r,JSON.parse(fs.readFileSync(process.argv[4])));}module.exports={check};
