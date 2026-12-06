'use strict';


function products(last,H){
 const bits=last+H+2,mod=(1n<<BigInt(bits))-1n,pascal=[];
 for(let n=0;n<bits;n++){const row=[1n];for(let j=1;j<n;j++)row.push(pascal[n-1][j-1]+pascal[n-1][j]);if(n)row.push(1n);pascal.push(row);}
 let P=[1n,2n];const values=[1n];
 for(let n=0;n<last;n++){
  const Q=Array(P.length).fill(0n),c=1n<<BigInt(n),powers=[1n];
  for(let i=1;i<P.length;i++)powers.push(powers.at(-1)*c&mod);
  for(let i=0;i<P.length;i++)for(let j=0;j<=i;j++)Q[j]=(Q[j]+P[i]*pascal[i][j]*powers[i-j])&mod;
  const next=Array(Math.min(bits,2*P.length-1)).fill(0n);
  for(let i=0;i<P.length;i++)for(let j=0;j<Q.length&&i+j<next.length;j++)next[i+j]=(next[i+j]+P[i]*Q[j])&mod;
  P=next;values.push(P[0]);
 }
 return values;
}
function elementary(weights){const e=[1n];for(const w of weights){e.push(0n);for(let j=e.length-1;j;j--)e[j]+=w*e[j-1];}return e;}
function divided(d,weights){const e=elementary(weights);let out=0n,f=1n;for(let j=1;j<e.length;j++){out+=f*e[j];f*=d+BigInt(j);}return out;}
function fixed(A,smallOrd,H,oddRatio,r=1){
 const K=1n<<BigInt(A), scale=1n<<BigInt(r),c=(oddRatio-1n)/K,weights=[[],[]],masks=[0n,0n];
 const small=smallOrd?0:1,large=1-small;
 const diff=()=>divided(K,weights[small])-c-scale*oddRatio*divided(scale*K,weights[large]);
 const base=()=>divided(1n,weights[0])-3n*divided(3n,weights[1]);
 for(let e=1;e<H;e++){
  const bit=1n<<BigInt(e);
  if(diff()&bit){weights[small].push(bit);masks[small]|=bit;}
  if(base()&bit){weights[large].push(bit);masks[large]|=bit;}
  if((diff()|base())&(2n*bit-1n))throw Error('fixed bit');
 }
 return masks;
}
function replay(){
 const Amax=46,rmax=48,Hmax=41,bits=Amax+Hmax+2,mask=(1n<<BigInt(bits))-1n;
 const D=products(Amax+rmax,Hmax);
 function ratio(A,r){let f=1n;for(let i=0;i<r;i++)f=f*D[A+i]&mask;return f;}
 let direct=0,bitPairs=0,highPowers=0,farSeparated=0;const examples=[];
 for(let A=4;A<=15;A++){
  let raw=1n,K=1n<<BigInt(A);for(let n=1n;n<2n*K;n+=2n)raw=raw*n&mask;
  if(raw!==(D[A]&mask))throw Error('double factorial');direct++;
 }
 for(const H of [3,5,9,16,24,32,40])for(const A of [4,7,16,32,45])for(const r of [1,2,3,6,12,24,47]){
  const K=1n<<BigInt(A),f=ratio(A,r);
  if((f-1n)%(4n*K)!==2n*K)throw Error('exact minimum valuation');
  for(const ord of [true,false]){
   const words=fixed(A,ord,H,f,r);if(words.some(x=>(x&2n)===0n))throw Error('least exponent');bitPairs++;
   if(A>=H){const h=Math.max(4,H),other=fixed(h,ord,H,ratio(h,r),r);
    if(other.join()!==words.join())throw Error('power stability');highPowers++;}
   if(r>=H){const other=fixed(A,ord,H,ratio(A,H),H);
    if(other.join()!==words.join())throw Error('separation stability');farSeparated++;}
   if(A===45&&r===47&&[16,32,40].includes(H))examples.push({H,smallOrd:ord,prefix:words.map(String)});
  }
 }
 return {direct,bitPairs,highPowers,farSeparated,examples};
}
module.exports={products,fixed,replay};
if(require.main===module)console.log(JSON.stringify(replay(),null,2));
