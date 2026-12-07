// Compare the exact finite objects in the proposed Rule 30 reduction.
const N = 4096;
const shift = BigInt(N+1);
const mask = (1n << BigInt(N+1))-1n;
let line = 1n << shift, hit = 0n;
const center = [];
for (let t=0;t<=N;t++) {
  center.push(Number((line >> shift) & 1n));
  // A black cell at coordinate x>=0 tests false for n=t+1+x.
  if (t<N) hit |= ((line>>shift)<<BigInt(t+1)) & mask;
  line = (line<<1n) ^ (line|(line>>1n));
}
let sumLine=0, sumRing=0, correction=0, checked=0;
const exceptional=[];
for (let n=0;n<=N;n++) {
  let row=1n;
  if (n>0) {
    const step=BigInt(n-1), wrapMask=(1n<<BigInt(n))-1n;
    for(let t=0;t<n;t++) {
      const left=((row<<1n)&wrapMask)|(row>>step);
      const right=(row>>1n)|((row&1n)<<step);
      row=left^(row|right);
    }
  }
  const ring=Number(row&1n), clear=((hit>>BigInt(n))&1n)===0n;
  if ((center[n]===ring)!==clear) throw Error("First-wrap criterion failed at "+n);
  const value=2*center[n]-1;
  sumLine+=value; sumRing+=2*ring-1;
  if(clear) {correction+=2*value; exceptional.push(n);}
  if(sumLine+sumRing!==correction) throw Error("Prefix failed at "+n);
  checked++;
}
console.log(JSON.stringify({endInclusive:N,checked,exceptional,sumLine,sumRing,correction}));
