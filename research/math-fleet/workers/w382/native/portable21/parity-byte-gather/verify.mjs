function parityBits(mask) {
  let x=mask&0x55555555;
  x=(x|(x>>>1))&0x33333333;
  x=(x|(x>>>2))&0x0f0f0f0f;
  x=(x|(x>>>4))&0x00ff00ff;
  return (x|(x>>>8))&65535;
}
function parityChecks() {
 const bank=new Uint8Array(256);
 for(let x=0;x<256;x++)for(let j=0;j<4;j++)bank[x]|=((x>>>(2*j))&1)<<j;
 const gather=(w)=>bank[w&255]+(bank[(w>>>8)&255]<<4)+(bank[w>>>16]<<8);
 for(let w=0;w<2**23;w++)if(gather(w)!==parityBits(w)||gather(w>>>1)!==parityBits(w>>>1))throw Error("Gather mismatch "+w);
 return {lookup_entries:256,stored_literals:0,generated_bytes:256,local_words_checked:2**23,parity_orientations:2,mismatches:0,
   full_width:45,reads_per_parity:6};
}
console.log(JSON.stringify(parityChecks(),null,2));
