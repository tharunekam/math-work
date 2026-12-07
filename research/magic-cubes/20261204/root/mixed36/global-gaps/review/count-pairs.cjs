function isqrt(n){
 if(n<0n)throw Error('negative');
 if(n<2n)return n;
 let z=1n<<BigInt((n.toString(2).length+1)>>1);
 for(;;){const t=(z+n/z)>>1n;if(t>=z)return z;z=t;}
}
function countAt(bound,cutoff){
 const U=BigInt(bound),H=BigInt(cutoff);let pairs=0n,above=0n,largest=0n;
 for(let h=1n;(h+1n)**3n-1n<=U;h++){
  // h(3x²+3hx+h²)<=U iff (2x+h)² <= (4 floor(U/h)-h²)/3.
  const q=U/h, r=isqrt((4n*q-h*h)/3n), x=(r-h)>>1n;
  if(x<1n)throw Error('empty real span');
  pairs+=x;
  const low=H>h?H-h:0n;if(x>low)above+=x-low;
  if(x+h>largest)largest=x+h;
 }
 return {upper:String(U),pairs:Number(pairs),above:Number(above),largest:Number(largest)};
}
function packetCounts(){const records=[];let last=countAt(0n,100000);
 for(let j=0;j<100;j++){const next=countAt(BigInt(j+1)*10n**13n,100000);
 records.push({j,L:last.upper,U:next.upper,pairs:next.pairs-last.pairs,above:next.above-last.above,
    cumulative_pairs:next.pairs,cumulative_above:next.above,maximum_upper_root:next.largest});last=next;}return records;}

console.log(JSON.stringify(packetCounts(),null,2));
