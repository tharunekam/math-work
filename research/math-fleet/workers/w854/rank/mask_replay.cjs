"use strict";
// Repeat the donor's odd-index bit pattern with native arbitrary-precision
// arithmetic, separately from the Eratosthenes and Lehmer index generators.
function auditMaskBatch(segments) {
  const max=Math.max(...segments.map(s=>s.cut)),small=new Uint8Array(max);
  const ps=[];
  for(let p=2;p<max;p++)if(!small[p]){ps.push(p);for(let i=p*p;i<max;i+=p)small[i]=1;}
  const masks=segments.map(s=>(1n<<BigInt(s.S))-1n);
  const sizes=[...new Set(segments.map(s=>s.S))];
  for(const p of ps)if(p%2){
    for(const S of sizes){
      const length=S+p;let bits=1n,span=p;
      while(span<length){bits|=bits<<BigInt(span);span*=2;}
      // cpat uses XOR, not complement over the unbounded naturals.
      const pat=bits^((1n<<BigInt(length))-1n);
      for(let i=0;i<segments.length;i++){
        const s=segments[i];if(s.S===S&&p<s.cut)masks[i]&=pat>>BigInt((s.A+(p+1)/2)%p);
      }
    }
  }
  const nibbles=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  function pop(n){let ans=0;for(const c of n.toString(16))ans+=nibbles[parseInt(c,16)];return ans;}
  return segments.map((s,i)=>{
    let o=0,c=s.start;
    for(const [t,d] of s.rows){
      const delta=pop((masks[i]>>BigInt(o))&((1n<<BigInt(t-o))-1n));c+=delta;
      if(c!==d)throw Error("Bit mask differs at "+s.index+":"+t+" got "+c+" expected "+d);
      o=t;
    }
    return {segment:s.index,start:s.A,odd_positions:s.S,prime_cutoff:s.cut,queries:s.rows.length,first:s.rows[0],last:s.rows.at(-1)};
  });
}
module.exports={auditMaskBatch};
