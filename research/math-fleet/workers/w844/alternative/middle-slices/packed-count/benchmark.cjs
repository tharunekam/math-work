// Compare the existing rank evaluator with five packed additions on physical W844 sieve masks.
const limits = [[14,4,2],[62,6,4],[254,8,5],[1022,10,7],[4094,12,9],[16382,14,11],[16384,16,10],[32768,16,11],[65534,16,12],[65536,17,12],[131072,18,13],[262144,19,14],[524286,19,15]];
const cache = new Map();
function masks(n) {
  const cells = Math.ceil(n / 32), length = 32 * cells;
  if (!cache.has(length)) {
    const full = (1n << BigInt(length)) - 1n;
    cache.set(length, [1,2,4,8,16].map(w => full / ((1n << BigInt(w)) + 1n)));
  }
  return cache.get(length);
}
function packedPop(x, n) {
  const ms = masks(n);
  for (let k=0;k<5;k++) {
    const w = BigInt(1<<k), m = ms[k];
    x = (x & m) + ((x >> w) & m);
  }
  return Number(x % 4294967295n);
}
const classes = new Map();
function classPop(x,n) {
  const [l,g,depth] = limits.find(v => n <= v[0]);
  if (!classes.has(l)) {
    const stride=BigInt(g);
    let periodic=1n;
    for(let j=0;j<depth;j++)periodic += periodic << (stride * (1n << BigInt(j)));
    classes.set(l,Array.from({length:g},(_,r)=>periodic<<BigInt(r)));
  }
  const masks=classes.get(l);
  let count=0n;
  for(let i=0;i<g;i++)count+=(x&masks[i])>>BigInt(i);
  return Number(count%((1n<<BigInt(g))-1n));
}
function simplePrimes(limit) {
  const composite = new Uint8Array(limit + 1), result = [];
  for(let p=2;p<=limit;p++)if(!composite[p]){
    result.push(p);
    for(let n=p*p;n<=limit;n+=p)composite[n]=1;
  }
  return result;
}
function inputs() {
  const rows=[], ps=simplePrimes(2341);
  const windows=[[0,32768],[524288,32768],[1048576,65536],[4718592,65536],[26214400,131072],[226492416,262144]];
  for (const [A,S] of windows) {
    const words = new Uint32Array(Math.ceil(S/32)).fill(0xffffffff);
    for(const p of ps.slice(1)) {
      if([17,43,97,251,977,1999].includes(p)) {
        for (const length of [Math.floor(S/7)+1,Math.floor(S/2)-3,S]) {
          const width=Math.ceil(length/32);
          const hex=[];
          let c=0;
          for(let i=width-1;i>=0;i--){
            let word=words[i];
            if(i===width-1 && length%32)word&=0xffffffff >>> (32-length%32);
            let scan=word>>>0;
            while(scan){scan=(scan&(scan-1))>>>0;c++}
            hex.push((word>>>0).toString(16).padStart(8,"0"));
          }
          rows.push({A,S,p,n:length,count:c,mask:BigInt("0x"+hex.join(""))});
        }
      }
      const first=((p-(2*A+1)%p)*((p+1)/2))%p;
      for(let j=first;j<S;j+=p)words[j>>>5]&=~(1<<(j&31));
    }
  }
  return rows;
}
function run() {
  const rows=inputs();
  for(const r of rows)if(classPop(r.mask,r.n)!==r.count || packedPop(r.mask,r.n)!==r.count)throw Error("rank mismatch");
  const samples={};
  for(const [name,f,cold] of [["donor",classPop,false],["packed",packedPop,false],["donor cold",classPop,true],["packed cold",packedPop,true]]) {
    const start=Date.now();let total=0;
    for(let rep=0;rep<24;rep++)for(const r of rows){if(cold){if(f===classPop)classes.clear();else cache.clear()} const n=f(r.mask,r.n);if(n!==r.count)throw Error("rank mismatch");total+=n;}
    samples[name]={runs:24*rows.length,ms:Date.now()-start,checksum:total};
  }
  return {samples,controls:rows.map(({mask,...rest})=>rest)};
}

function resetMasks(kind) { (kind === classPop ? classes : cache).clear(); }
module.exports = {classPop,packedPop,simplePrimes,resetMasks};
if (require.main === module) console.log(JSON.stringify(run(),null,2));
