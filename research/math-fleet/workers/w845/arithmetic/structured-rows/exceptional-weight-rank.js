'use strict';
const T=10080,p=new Uint8Array(T);p[0]=1;let D=1n;
for(let k=1;k<=9;k++){D^=D<<BigInt(k);for(let n=k;n<T;n++)p[n]^=p[n-k];}
function nullity(weights){
 const ok=new Uint8Array(T+1);
 for(let n=0;n<=T;n++)if(!weights.some(k=>n%k===0))ok[n]=1;
 const piv=new Map();let mask=0n, columns=0;
 for(let n=0;n<46;n++)if(ok[n])mask|=1n<<BigInt(n);
 for(let j=0;j<T;j++){
  if(p[j]){columns++;let col=(D&mask)<<BigInt(j);
   while(col){const r=col&-col,b=piv.get(r);if(b!==undefined){col^=b;continue;}piv.set(r,col);break;}
  }
  mask>>=1n;if(ok[j+46])mask|=1n<<45n;
 }
 return columns-piv.size;
}
module.exports={nullity};
if(require.main===module){
 const a=[];for(let m=1;m<256;m++){const w=Array.from({length:8},(_,j)=>j+2).filter(k=>m&1<<(k-2));a.push([w,nullity(w)]);}
 console.log(JSON.stringify(a));
}
