"use strict";
const fs = require('node:fs');
const crypto = require('node:crypto');
const source = fs.readFileSync(process.argv[2]);
if (crypto.createHash('sha256').update(source).digest('hex') !== '41ee7a142c893d4a9f9e2a466b0e2173178460520b6624014873070f11547c51') throw Error('Incorrect source');
function verifyWindowArithmetic(){
 const n=218,mask=(1n<<218n)-1n,L=((1n<<(4n*218n))-1n)/15n,W=Array.from({length:15},(_,i)=>{const d=i+1,S=4n*BigInt(d);return{d,G:((1n<<(15n*S))-1n)/((1n<<S)-1n),end:14n*S,V:L&((1n<<(4n*BigInt(n-14*d)))-1n)}});
 const stages=[128,64,32,16,8,4,2,1].map(q=>{const k=BigInt(q);return[3n*k,((1n<<k)-1n)*(((1n<<1024n)-1n)/((1n<<(4n*k))-1n))]});
 const spread=x=>{for(const [k,m]of stages)x=(x|(x<<k))&m;return x},need=(v,m)=>{if(!v)throw Error(m)};
 let count=0,full=0,windows=0;
 for(let i=0;i<n;i++)need(spread(1n<<BigInt(i))===1n<<BigInt(4*i),"Invalid spread "+i);
 for(const {d,G,end,V} of W){let expanded=0n;for(let k=0;k<15;k++)expanded|=1n<<BigInt(4*k*d);need(expanded===G,"Invalid kernel "+d);
  let val=0n;for(let a=0;a<n-14*d;a++)val|=1n<<BigInt(4*a);need(V===val,"Invalid start mask "+d);
  for(let p=0;p<n;p++){const one=spread(1n<<BigInt(p)),pure=one*G>>end,rest=spread(mask^(1n<<BigInt(p)))*G>>end;let target=0n;
   for(let a=0;a<n-14*d;a++){const bit=4n*BigInt(a),inside=p>=a&&p<=a+14*d&&(p-a)%d===0;need(Number((pure>>bit)&15n)===+inside,"Wrong one-mark coefficient");need(Number((rest>>bit)&15n)===15-Number(inside),"Carry in complement");if(inside)target|=1n<<bit;count++;full++;}
   const covers=V&(pure|(pure>>1n)|(pure>>2n)|(pure>>3n));need(covers===target,"Wrong any-red test");
   const fourteen=V&(rest>>1n)&(rest>>2n)&(rest>>3n);need(fourteen===V&&((fourteen&rest)=== (V^target)),"Wrong 14/15 threshold");
  }
  windows+=n-14*d;
 }
 need(windows===1590&&count===346620,"Wrong complete interval count");
 return {orders:15,positions:n,starts:windows,one_hot_spread:218,single_mark_window_coefficients:count,one_missing_window_coefficients:full,threshold_and_full_red_tests:2*n*15};
}
console.log(JSON.stringify(verifyWindowArithmetic()));
