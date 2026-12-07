// Compare the conditional counting estimate with complete odd-factorial histograms.
'use strict';
const limit=1<<18;
const units=new Uint16Array(limit);
units[0]=1;
for(let n=1;n<limit;n++){
  let odd=n;
  while(odd%2===0) odd/=2;
  units[n]=units[n-1]*odd%256;
}
let checked=0,blocks=0,largestExcess=0;
for(let h=1;h<=8;h++){
  const mod=2**h;
  for(let B=Math.max(1,2*h-1);B<=17;B++){
    const length=2**B;
    const offsets=[...new Set([0,1,2,3,Math.floor(limit/length/2),Math.floor(limit/length)-1])];
    for(const block of offsets.filter(b=>(b+1)*length<=limit)){
      blocks++;
      const tally=new Uint32Array(mod*mod);
      for(let n=block*length;n<(block+1)*length;n++) tally[(n%mod)*mod+units[n]%mod]++;
      const center=2**(B-2*h+1), bound=2**(B-1);
      for(let r=0;r<mod;r++) for(let u=1;u<mod;u+=2) {
        const diff=tally[r*mod+u]-center;
        if(diff*diff>bound) throw Error('conditional bound failed');
        largestExcess=Math.max(largestExcess,Math.abs(diff));
        checked++;
      }
    }
  }
}
const result={integer_range:[0,limit-1],modulus_powers:[1,8],aligned_blocks:blocks,
  low_residue_and_unit_counts:checked,largest_absolute_difference_from_mean:largestExcess,
  verified:'(count-2^(B-2h+1))^2 <= 2^(B-1)'};
if(require.main===module) process.stdout.write(JSON.stringify(result,null,2)+'\n');
module.exports=result;
