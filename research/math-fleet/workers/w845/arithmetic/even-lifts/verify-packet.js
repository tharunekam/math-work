"use strict";
function verifyPacket(packet) {
  const H=packet.unshifted_through,words=packet.rows;
  if(!Number.isSafeInteger(H)||H<1||packet.official_shifted_through!==H+9||words.length!==9||
     words.some((w,i)=>typeof w!=="string"||w.length!==Math.floor(H/(i+1))||!/^[+-]*$/.test(w)))throw Error("invalid row packet");
  let partial=[1n,...Array(H).fill(0n)];
  for(let k=1;k<=9;k++) {
    const next=Array(H+1).fill(0n);
    for(let n=0;n<=H;n++)for(let j=0;j*k<=n;j++) {
      const sign=j===0||words[k-1][j-1]==="+"?1n:-1n;
      next[n]+=sign*partial[n-j*k];
    }
    partial=next;
  }
  const counts={"-1":0,"0":0,"1":0};
  for(const x of partial){if(x < -1n || x > 1n)throw Error("nonflat");counts[x.toString()]++;}
  for(const k of Object.keys(counts))if(counts[k]!==packet.counts[k])throw Error("count mismatch");
  return {unshifted_through:H,shifted_through:H+9,counts,coefficients:partial.map(String),kernel_verdict:null};
}

module.exports = {verifyPacket};
if (require.main === module) {
  const fs=require("node:fs");
  const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  process.stdout.write(JSON.stringify(verifyPacket(packet),null,2)+"\n");
}
