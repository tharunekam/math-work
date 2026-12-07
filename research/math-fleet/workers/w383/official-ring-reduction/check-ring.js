"use strict";

function table(maxN) {
  let line=1n<<BigInt(maxN);
  const low=(1n<<BigInt(2*maxN+1))-1n;
  const trueRows=[];
  for(let t=0;t<=maxN;t++) {
    trueRows.push(line);
    line=((line<<1n)^(line|(line>>1n))) & low;
  }
  let correction=0, diagonal=0, actual=0, allWhite=0;
  for(let n=0;n<=maxN;n++) {
    let d=1n;
    if(n>0){
      const bits=BigInt(n),mask=(1n<<bits)-1n;
      for(let t=0;t<n;t++){
        const left=((d<<1n)&mask)|(d>>(bits-1n));
        const right=(d>>1n)|((d&1n)<<(bits-1n));
        d=left^(d|right);
      }
    }
    const center=Number((trueRows[n]>>BigInt(maxN))&1n),ring=Number(d&1n);
    let gate=true;
    for(let t=0;t<n;t++) if((trueRows[t]>>BigInt(maxN+n-1-t))&1n){gate=false;break}
    if((center===ring)!==gate)throw Error('Mismatch at '+n);
    const s=2*center-1,r=2*ring-1;
    actual+=s;diagonal+=r;if(gate){correction+=r;allWhite++}
    if(actual+diagonal!==2*correction)throw Error('Signed identity at '+n);
  }
  return {horizons:maxN+1,actual,diagonal,correction,allWhite};
}

if (require.main === module) {
  const horizon = Number(process.argv[2] ?? 2048);
  if (!Number.isSafeInteger(horizon) || horizon < 0) throw new Error("Expected a nonnegative integer horizon");
  console.log(JSON.stringify(table(horizon), null, 2));
}
module.exports = { table };
