function censusAudit() {
  const result={translated_blocks:0,driver_words:0,word_seed_pairs:0,physical_updates:0,
    nonwhite_surviving_pairs:0,all_surviving_pairs:0,common_witness_seeds:0,blocks_with_common_witness:0};
  for (let p=1;p<=7;p++) for (let k=0;k<=4;k++) {
    if (k*p>12) continue;
    for (const [a,e,m] of [[0,0,1],[5,1,3],[92,3,5]]) {
      const h=k*p, count=2**h, stays=new Uint8Array(count);
      let total=0, nonwhite=0;
      for (let z=0;z<2**p;z++) {
        const bit=t=>(z >>> (t%p)) & 1;
        let survived=0;
        for (let i=0;i<count;i++) {
          let x=BigInt(a+(2**e)*m*i), accepted=true;
          for (let t=0;t<e+h;t++) {
            const w=bit(t);
            if (t>=e && w===1 && Number(x&1n)===bit(t+1)) { accepted=false; break; }
            x=(x>>1n) ^ (x | ((x<<1n)+BigInt(w)));
            result.physical_updates++;
          }
          if (accepted) { survived++; if (z) stays[i]=1; }
          result.word_seed_pairs++;
        }
        let zeros=0;
        for (let t=0;t<p;t++) if (!bit(t)) zeros++;
        if (survived!==2**(k*zeros)) throw Error("single-word census");
        total+=survived;
        if (z) nonwhite+=survived;
        result.driver_words++;
      }
      if (total!==(2**k+1)**p || nonwhite+count!==total) throw Error("full census");
      const common=stays.reduce((n,b)=>n+1-b,0);
      if (Math.max(0,count-nonwhite)>common) throw Error("distinct common seeds");
      if (common) result.blocks_with_common_witness++;
      result.common_witness_seeds+=common;
      result.translated_blocks++;
      result.nonwhite_surviving_pairs+=nonwhite;
      result.all_surviving_pairs+=total;
    }
  }
  return result;
}

console.log(JSON.stringify(censusAudit(),null,2));
