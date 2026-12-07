'use strict';
function factorialUnit(b){
 const n=2**b,odd=new Int32Array(n);odd[0]=1;
 for(let i=1;i<n;i++)odd[i]=i%2?odd[i-1]*i%n:odd[i-1];
 return x=>{let f=1;const mask=BigInt(n-1);while(x){f=f*odd[Number(x&mask)]%n;if(b===2&&((x>>2n)&1n))f=(n-f)%n;x>>=1n;}return f;};
}
function replay(maxOdd=127,Bmax=14){
 const fs=new Map();function F(b){if(!fs.has(b))fs.set(b,factorialUnit(b));return fs.get(b);}
 const rows=[];
 for(let u=1;u<=maxOdd;u+=2){
  const h=Math.ceil(Math.log2(u)),last=F(Bmax)((BigInt(u)<<BigInt(Bmax))-1n);
  let b=2;while(b<=Bmax && last%2**b===1)b++;
  if(b>Bmax){rows.push({u,undecidedPrecision:Bmax});continue;}
  const maxS=2**b,ss=[];let checked=0;
  for(let s=1;s<=maxS;s++){
   const g=BigInt(u)<<BigInt(s);if(g<=18n&&g!==2n)continue;
   const m=Math.min(b,s+1),unit=F(m);
   if(unit(g-1n)===1){ss.push(s);continue;}
   for(let A=Math.max(4,s+h);A<s+h+m-1;A++){
     const K=1n<<BigInt(A);
     if(K<=g || BigInt(A-1)*(g-2n)>=K+BigInt(A) || (K<=256n&&g!==2n))continue;
     checked++;
     const stronger=F(Math.min(s+1,20));
     if(stronger(K+g-1n)===stronger(K-1n)){ss.push(s);break;}
   }
  }
  rows.push({u,firstFailingPrecision:b,stableResidue:last%2**b,maximumExponentChecked:maxS,survivingExponents:ss,nearPowerChecks:checked});
 }
 return rows;
}
module.exports={factorialUnit,replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
