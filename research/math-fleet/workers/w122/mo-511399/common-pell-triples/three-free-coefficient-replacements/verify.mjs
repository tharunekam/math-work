// Recover every triple of coefficients in [1,M] that gives square products at two fixed heights.
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function squareRoot(n) {
  if (n < 2n) return n;
  let u = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (u + n / u) >> 1n;
    if (next >= u) return u;
    u = next;
  }
}

function kernelColumn(h, M) {
  if (!Number.isSafeInteger(h * M + 1)) throw Error('oversized anchor column');
  const bound = Math.min(M, Math.floor(Math.sqrt(h * M + 1)));
  const composite = new Uint8Array(bound + 1);
  const left = new Float64Array(M + 1);
  const kernel = new Float64Array(M + 1).fill(1);
  const largest = new Uint32Array(M + 1);
  for (let a = 1; a <= M; ++a) left[a] = 1 + h*a;
  for (let p = 2; p <= bound; ++p) {
    if (composite[p]) continue;
    for (let n = p*p; n <= bound; n += p) composite[n] = 1;
    let r = h % p;
    if (!r) continue;
    let u = 1, v = 0, s = p;
    while (s) {
      const q = Math.floor(r / s);
      [r, s] = [s, r - q*s];
      [u, v] = [v, u - q*v];
    }
    const residue = ((p-u) % p+p) % p;
    for (let a = residue; a <= M; a += p) {
      let n = left[a], odd = 0;
      do { n /= p; odd ^= 1; } while (n % p === 0);
      left[a] = n;
      if (odd) { kernel[a] *= p; largest[a] = p; }
    }
  }
  for (let a = 1; a <= M; ++a) {
    const t = left[a];
    if (t > M) {
      const u = Math.floor(Math.sqrt(t));
      if (u*u !== t) kernel[a] = 0;
    } else if (t > 1) {
      kernel[a] *= t;
      largest[a] = t;
    }
  }
  return {kernel, largest};
}

function joinPair(h, k, M, consume) {
  const A = kernelColumn(h, M), B = kernelColumn(k, M);
  const d = A.kernel, e = B.kernel, eligible = [], span = new Float64Array(M+1);
  for (let a = 1; a <= M; ++a) {
    if (!d[a] || !e[a]) continue;
    const cap = Math.max(M-a, a-1)**2, u = d[a]/gcd(d[a], e[a]);
    if (u > cap/e[a]) continue;
    span[a] = u*e[a];
    eligible.push(a);
  }
  const ids = Uint32Array.from(eligible);
  ids.sort((a,b) => d[a]-d[b] || e[a]-e[b] || a-b);
  const repeats = [];
  for (let i=0; i<ids.length;) {
    let j=i+1;
    while (j<ids.length && d[ids[i]]===d[ids[j]] && e[ids[i]]===e[ids[j]]) ++j;
    if (j>i+1) repeats.push([i,j]);
    i=j;
  }
  function find(x,y) {
    let lo=0, hi=ids.length;
    while (lo<hi) {
      const m=(lo+hi)>>>1, z=ids[m];
      if (d[z]<x || (d[z]===x && e[z]<y)) lo=m+1;
      else hi=m;
    }
    return lo;
  }
  let checks=0, matches=0;
  for (const a of eligible) {
    if (span[a] > (M-a)**2) continue;
    const useFirst=A.largest[a]>=B.largest[a], p=useFirst?A.largest[a]:B.largest[a];
    if (!p) {
      for (const [lo,hi] of repeats) for(let i=lo;i<hi;++i) if(ids[i]>a)
        for(let j=i+1;j<hi;++j) {consume(a,ids[i],ids[j]);++matches;}
      continue;
    }
    const chosen=useFirst?d:e;
    for(let b=a+p;b<=M;b+=p) {
      if (!span[b] || chosen[b]%p!==0) continue;
      ++checks;
      const g=gcd(d[a],d[b]), t=d[a]/g, u=d[b]/g;
      if(t>(1+h*M)/u)continue;
      const q=gcd(e[a],e[b]), v=e[a]/q, w=e[b]/q;
      if(v>(1+k*M)/w)continue;
      const x=t*u,y=v*w;
      for(let i=find(x,y);i<ids.length;++i) {
        const c=ids[i];
        if(d[c]!==x || e[c]!==y)break;
        if(c>a && c!==b){consume(a,Math.min(b,c),Math.max(b,c));++matches;}
      }
    }
  }
  return {eligible:eligible.length,checks,matches};
}

function solveSource(source, M) {
  const groups=new Map(), result=[];
  for(let i=0;i<3;++i) for(let j=i+1;j<4;++j) for(let k=j+1;k<5;++k) {
    const indices=[i,j,k], heights=indices.map(n=>source.heights[n]);
    const ordinary=heights.filter(h=>Number.isSafeInteger(Number(h)*M+1));
    if(ordinary.length<2)throw Error('three large heights');
    const selected=ordinary.slice(-2), third=heights.find(h=>!selected.includes(h));
    const key=selected.join('/');
    if(!groups.has(key))groups.set(key,{selected,others:[]});
    const entry={heights,third,hits:[]};
    groups.get(key).others.push(entry);
    result.push(entry);
  }
  const pairs=[];
  for(const {selected,others} of groups.values()) {
    const stat=joinPair(Number(selected[0]),Number(selected[1]),M,(a,b,c)=>{
      for(const r of others){
        const h=BigInt(r.third), v=(1n+BigInt(a)*h)*(1n+BigInt(b)*h)*(1n+BigInt(c)*h),y=squareRoot(v);
        if(y*y===v)r.hits.push([a,b,c]);
      }
    });
    pairs.push({heights:selected,...stat});
  }
  for (const r of result) r.hits.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]);
  return {source:source.abc,pairs,fields:result.map(({heights,hits})=>({heights,hits}))};
}

const sources=[
 {
  "abc": [
   1,
   2,
   53
  ],
  "heights": [
   "1",
   "8",
   "12",
   "25",
   "840"
  ]
 },
 {
  "abc": [
   1,
   5,
   26
  ],
  "heights": [
   "1",
   "4",
   "24",
   "97",
   "17480760"
  ]
 },
 {
  "abc": [
   1,
   8,
   28440881
  ],
  "heights": [
   "1",
   "666",
   "609960",
   "3555109",
   "20720703"
  ]
 },
 {
  "abc": [
   1,
   10,
   1407
  ],
  "heights": [
   "1",
   "36",
   "624",
   "1057",
   "96236"
  ]
 },
 {
  "abc": [
   1,
   11,
   316075
  ],
  "heights": [
   "3",
   "15",
   "29",
   "28733",
   "237629"
  ]
 },
 {
  "abc": [
   1,
   24,
   97
  ],
  "heights": [
   "1",
   "3",
   "5",
   "26",
   "3480"
  ]
 },
 {
  "abc": [
   3,
   19,
   7858099
  ],
  "heights": [
   "8",
   "101",
   "161",
   "97921",
   "137861"
  ]
 },
 {
  "abc": [
   5,
   24,
   3749
  ],
  "heights": [
   "1",
   "7",
   "31",
   "145",
   "3432"
  ]
 },
 {
  "abc": [
   1,
   55,
   276
  ],
  "heights": [
   "4",
   "8",
   "17",
   "89",
   "4870844"
  ]
 },
 {
  "abc": [
   1,
   84,
   10333
  ],
  "heights": [
   "2",
   "11",
   "122",
   "399",
   "45010680"
  ]
 },
 {
  "abc": [
   1,
   571,
   27409
  ],
  "heights": [
   "47",
   "89",
   "189",
   "911",
   "564932600111"
  ]
 },
 {
  "abc": [
   1,
   119191,
   1183924204
  ],
  "heights": [
   "9932",
   "18704",
   "39729",
   "189881",
   "222743219182025507229956"
  ]
 }
];
const alternatives=[
 {
  "source": [
   1,
   2,
   53
  ],
  "heights": [
   "1",
   "8",
   "25"
  ],
  "abc": [
   2,
   15,
   767
  ]
 },
 {
  "source": [
   1,
   2,
   53
  ],
  "heights": [
   "1",
   "12",
   "25"
  ],
  "abc": [
   53,
   80,
   106133
  ]
 },
 {
  "source": [
   1,
   5,
   26
  ],
  "heights": [
   "1",
   "4",
   "24"
  ],
  "abc": [
   5,
   1457,
   30602
  ]
 }
];
function verifyControl(){
 const rows=[[1,3,5],[1,8,12],[3,5,7]];let tests=0;
 for(const [h,k,t] of rows){
  const fast=new Set(), direct=new Set();
  joinPair(h,k,100,(a,b,c)=>{const v=(1+a*t)*(1+b*t)*(1+c*t);if(Math.floor(Math.sqrt(v))**2===v)fast.add([a,b,c].join('/'));});
  for(let a=1;a<=100;a++)for(let b=a+1;b<=100;b++)for(let c=b+1;c<=100;c++){
   tests++;
   if([h,k,t].every(x=>{let v=(1+a*x)*(1+b*x)*(1+c*x);return Math.floor(Math.sqrt(v))**2===v;}))direct.add([a,b,c].join('/'));
  }
  if(fast.size!==direct.size||[...direct].some(k=>!fast.has(k)))throw Error('control mismatch');
 }
 if(tests!==485100)throw Error('incomplete control');
}
function verify(M=250000){
 verifyControl();
 const results=sources.map(o=>solveSource(o,M));
 if(M===250000) for(const r of results)for(const f of r.fields){
  const wanted=alternatives.filter(q=>q.source.join('/')===r.source.join('/')&&q.heights.join('/')===f.heights.join('/')).map(q=>q.abc);
  if(r.source[2]<=M)wanted.push(r.source);
  if(wanted.map(s=>s.join('/')).sort().join('|')!==f.hits.map(s=>s.join('/')).sort().join('|'))throw Error('signature mismatch: '+f.heights);
 }
 return results;
}
export {joinPair,solveSource,verify,sources};
if(typeof process!=='undefined'&&process.argv[1]&&import.meta.url===(await import('node:url')).pathToFileURL(process.argv[1]).href)
 console.log(JSON.stringify(verify(Number(process.argv[2]||250000))));
