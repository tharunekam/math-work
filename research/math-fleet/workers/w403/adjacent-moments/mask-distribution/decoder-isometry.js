function verify(width, R) {
 const scale=1n<<BigInt(R),N=width+R+1,workBits=N+R,mask=(1n<<BigInt(workBits))-1n;
 const levels=Math.ceil(workBits/R)+4, modulus=1<<(width-1);
 const seen=new Uint8Array(modulus),seenLow=new Uint8Array(modulus);
 function add(state,weight){
   for(let d=1;d<levels;d++) {
      state[d]=(state[d]+BigInt(d)*weight*state[d+1])&mask;
   }
 }
 function squareBits(n){let value=0n;for(let i=0;n>0n;n>>=1n,i++) if(n&1n)value+=1n<<BigInt(2*i);return value;}
 let testCount=0,carryCount=0;
 for(let i=0;i<modulus;i++){
   const n=BigInt(2*i+1),a=Array(levels+1).fill(1n);
   for(let j=0;j<width;j++)if((n>>BigInt(j))&1n)add(a,scale<<BigInt(j));
   const b=Array(levels+1).fill(1n);let z=0n;
   for(let j=0;j<N;j++){
      const bit=1n<<BigInt(j);
      if((a[3]-b[1])&(scale*bit)){z+=bit;add(b,scale*bit);}
   }
   if(a[3]!==b[1] || ((z-3n*n)%(4n*scale))!==0n)throw Error('decode');
   const h=(z-3n*n)/(4n*scale),key=Number(h&BigInt(modulus-1)),low=Number((z>>1n)&BigInt(modulus-1));
   if(seen[key]++ || seenLow[low]++)throw Error('residue collision');
   const c=squareBits(3n*n)-6n*squareBits(n)-3n*n*n;
   const prec=Math.min(R,width+1);
   if(((4n*h-c)&((1n<<BigInt(prec))-1n))!==0n)throw Error('quadratic mask');
   const A=Math.max(width+2,R+2),L=Math.min(width,R)-1,mm=(1n<<BigInt(L))-1n;
   const forced=(z>>BigInt(A))&mm, raw=(h>>BigInt(A-R-2))&mm;
   if(forced!==raw){if(forced!==((raw+1n)&mm))throw Error('carry');carryCount++;}
   testCount++;
 }
 return {width,R,masks:testCount,distinct_high:seen.reduce((a,b)=>a+(b===1),0),additional_carries:carryCount};
}
function replay(){const results=[];for(const w of [6,9,12,14])for(const R of [2,3,5,8,11,16,21])results.push(verify(w,R));return results;}
console.log(JSON.stringify(replay(), null, 2));
