function directColumns(h, t) {
  const bit = (v, i) => Math.floor(v / 2 ** i) % 2;
  return bit(h,t) + 3 * bit(h*h,2*t) + 9 * bit(h*h,2*t+1);
}
function encodedHeight(h) {
  let place = 1n, value = 0n, hBits = h, squareBits = h*h;
  while (hBits || squareBits) {
    const a = hBits % 2, b = squareBits % 2, c = Math.floor(squareBits/2) % 2;
    value += place * BigInt(a+3*b+9*c);
    hBits = Math.floor(hBits/2);
    squareBits = Math.floor(squareBits/4);
    place *= 27n;
  }
  return value;
}
const codes = Array.from({length:512}, (_,h)=>encodedHeight(h));
const sums = new Set();
for (let i=0;i<codes.length;i++) for (let j=i;j<codes.length;j++) {
  const e = codes[i]+codes[j];
  if (sums.has(e)) throw Error("equal height-pair sums");
  sums.add(e);
  let f=e, height=0, square=0;
  for (let t=0;f>0n;t++,f/=27n) {
    const col = Number(f%27n);
    if (col!==directColumns(i,t)+directColumns(j,t)) throw Error("marker digit collision");
    height += (col%3)*2**t;
    square += (Math.floor(col/3)%3)*4**t + Math.floor(col/9)*2*4**t;
  }
  if(height!==i+j || square!==i*i+j*j) throw Error("moment mismatch");
}
const q=[2,3,3,4,3], words=[];
function grow(raw, target) {
  if (raw.length===target) {
    let n=0n,prior=0n,f=1n,g=1n;
    for(let j=0;j<raw.length;j++) {
      const index=j+1, t=Math.log2(index), marked=Number.isInteger(t);
      const mark=marked?directColumns(target,t):0;
      n+=f*BigInt(raw[j]+2*q[j]*mark);
      f*=BigInt(2*q[j]*(marked?27:1));
      prior+=g*BigInt(raw[j]+q[j]);
      g*=BigInt(4*q[j]);
    }
    words.push({n,prior});
    return;
  }
  for(let u=0;u<q[raw.length];u++) grow([...raw,u],target);
}
for(let h=0;h<=q.length;h++) grow([],h);
const oldSums=new Map();
let pairs=0,repeats=0;
for(let a=0;a<words.length;a++) for(let b=a;b<words.length;b++) {
  const x=words[a].n+words[b].n,y=words[a].prior+words[b].prior;
  if(oldSums.has(x)) {
    if(oldSums.get(x)!==y) throw Error("new equality did not reflect old equality");
    repeats++;
  } else oldSums.set(x,y);
  pairs++;
}
const stages=[1,2,3,7,8,16,31,32,64,128,256,1024,100000,1000000].map(k=>{
  const markers=Math.floor(Math.log2(k))+1;
  const charge = (27n**BigInt(markers)-1n).toString(2).length;
  return {height:k,markers,markerBits:charge,oldExcessBits:2*k,newExcessBits:k+charge};
});
const result={heights:codes.length,heightPairs:sums.size,words:words.length,wordPairs:pairs,distinctNewSums:oldSums.size,repeatedNewSums:repeats,stages};
const localSums = new Set();
for (const a of [0,1,3,4,9,10,12,13]) for (const b of [0,1,3,4,9,10,12,13]) localSums.add(a+b);
if (localSums.size!==27 || 27n**5n>4n**12n) throw Error("ternary range");
result.localTagSumStates=localSums.size;
result.budgetIntegerComparison={left:(27n**5n).toString(),right:(4n**12n).toString()};
console.log(JSON.stringify(result,null,2));
