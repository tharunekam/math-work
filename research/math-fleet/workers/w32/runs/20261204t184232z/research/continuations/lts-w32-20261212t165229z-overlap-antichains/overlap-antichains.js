// Exact BigInt experiment, Node.js; research only.
const primes=[[2,1],[3,2],[4,1],[5,2],[10,1],[10,3],[8,7],[11,4]].map(([x,y])=>[BigInt(x),BigInt(y)]);
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], norm=([x,y])=>x*x+y*y, conj=([x,y])=>[x,-y];
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
function experiment(){
let out=[];
for(const [g,r,k] of [[4,2,2],[5,3,4],[6,3,4],[6,4,5],[7,4,5],[8,5,6],[8,6,7]]){
 const P=primes.slice(0,g).map(norm),M=P.reduce((a,b)=>a*b,1n);
 const supports=Array.from({length:1<<g},(_,i)=>i).filter(i=>pop(i)===r);
 for(const mode of ["cluster","spread"]){
 let entries=[];
 for(const S of supports){
  let ids=Array.from({length:g},(_,i)=>i).filter(i=>S>>i&1);
  let words=Array.from({length:1<<r},(_,i)=>i);
  if(mode==="cluster")words.sort((a,b)=>pop(a)-pop(b)||a-b);
  else {let chosen=[0];while(chosen.length<k){let remain=words.filter(x=>!chosen.includes(x));remain.sort((a,b)=>Math.min(...chosen.map(c=>pop(b^c)))-Math.min(...chosen.map(c=>pop(a^c)))||a-b);chosen.push(remain[0]);}words=chosen;}
  for(const w of words.slice(0,k)){
   let z=[1n,0n], bits=0;
   ids.forEach((j,t)=>{if(w>>t&1)bits|=1<<j;z=mul(z,w>>t&1?conj(primes[j]):primes[j]);});
   // canonical odd-real even-imag representative, preserving orientation
   if(z[0]%2n===0n)z=mul(z,[0n,1n]);
   if(z[0]<0n)z=z.map(x=>-x);
   let Q=norm(z);if(M%Q)throw Error("norm");
   entries.push({S,bits,z,Q,pt:conj(z).map(x=>x*(M/Q))});
  }
 }
 for(const twist of ["aligned","conjugated"]){
 let A=entries.map(e=>e.pt), B=entries.map(e=>mul(twist==="aligned"?e.pt:conj(e.pt),[0n,1n]));
 let setA=new Set(A.map(String)),setB=new Set(B.map(String));
 if(setA.size!==entries.length||setB.size!==entries.length||B.some(b=>setA.has(String(b))))throw Error("sets");
 let labels=new Set(),sig=new Set(),div=0n,pinned=0,checks=0,exclusive=new Map();
 for(let i=0;i<A.length;i++){
 let local=new Set();
 for(let j=0;j<B.length;j++){
  const d=norm([A[i][0]-B[j][0],A[i][1]-B[j][1]]);
  labels.add(d);local.add(d);div=gcd(div,d);
  // valuation two in reduced rational squared distance d/M^2 iff d not divisible by p.
  let mask=0;for(let t=0;t<g;t++)if(d%P[t]!==0n)mask|=1<<t;
  let e=entries[i], f=entries[j], predicted=e.S&f.S&(twist==="conjugated"?~(e.bits^f.bits):(e.bits^f.bits));
  if(mask!==predicted)throw Error("valuation");checks++;
  sig.add(mask);
  // h=r-1 for the complete equal-weight support family
  if(pop(mask)===r){if(e.S!==f.S||mask!==e.S)throw Error("exclusive");if(!exclusive.has(e.S))exclusive.set(e.S,new Set());exclusive.get(e.S).add(d);}
 }
 pinned=Math.max(pinned,local.size);
 }
 let R2=A.reduce((m,z)=>norm(z)>m?norm(z):m,0n);
 out.push({g,r,k,mode,twist,n:A.length,K:labels.size,pinned,signatures:sig.size,exclusive:[...exclusive.values()].reduce((n,s)=>n+s.size,0),checks,gcd:String(div),radius2:String(R2),period:String(M),primitive_subperiod:div===2n&&R2<2n*M*M});
 }
 }
}
return out;
}

const expected = [
  {
    "g": 4,
    "r": 2,
    "k": 2,
    "mode": "cluster",
    "twist": "aligned",
    "n": 12,
    "K": 82,
    "pinned": 12,
    "signatures": 4,
    "exclusive": 0,
    "checks": 144,
    "gcd": "58",
    "radius2": "15798185",
    "period": "32045",
    "primitive_subperiod": false
  },
  {
    "g": 4,
    "r": 2,
    "k": 2,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 12,
    "K": 72,
    "pinned": 12,
    "signatures": 11,
    "exclusive": 12,
    "checks": 144,
    "gcd": "2",
    "radius2": "15798185",
    "period": "32045",
    "primitive_subperiod": true
  },
  {
    "g": 4,
    "r": 2,
    "k": 2,
    "mode": "spread",
    "twist": "aligned",
    "n": 12,
    "K": 65,
    "pinned": 12,
    "signatures": 11,
    "exclusive": 12,
    "checks": 144,
    "gcd": "2",
    "radius2": "15798185",
    "period": "32045",
    "primitive_subperiod": true
  },
  {
    "g": 4,
    "r": 2,
    "k": 2,
    "mode": "spread",
    "twist": "conjugated",
    "n": 12,
    "K": 65,
    "pinned": 12,
    "signatures": 11,
    "exclusive": 12,
    "checks": 144,
    "gcd": "2",
    "radius2": "15798185",
    "period": "32045",
    "primitive_subperiod": true
  },
  {
    "g": 5,
    "r": 3,
    "k": 4,
    "mode": "cluster",
    "twist": "aligned",
    "n": 40,
    "K": 945,
    "pinned": 40,
    "signatures": 16,
    "exclusive": 0,
    "checks": 1600,
    "gcd": "2",
    "radius2": "9479840305",
    "period": "3236545",
    "primitive_subperiod": true
  },
  {
    "g": 5,
    "r": 3,
    "k": 4,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 40,
    "K": 704,
    "pinned": 40,
    "signatures": 26,
    "exclusive": 40,
    "checks": 1600,
    "gcd": "2",
    "radius2": "9479840305",
    "period": "3236545",
    "primitive_subperiod": true
  },
  {
    "g": 5,
    "r": 3,
    "k": 4,
    "mode": "spread",
    "twist": "aligned",
    "n": 40,
    "K": 963,
    "pinned": 40,
    "signatures": 26,
    "exclusive": 20,
    "checks": 1600,
    "gcd": "2",
    "radius2": "9479840305",
    "period": "3236545",
    "primitive_subperiod": true
  },
  {
    "g": 5,
    "r": 3,
    "k": 4,
    "mode": "spread",
    "twist": "conjugated",
    "n": 40,
    "K": 675,
    "pinned": 40,
    "signatures": 26,
    "exclusive": 40,
    "checks": 1600,
    "gcd": "2",
    "radius2": "9479840305",
    "period": "3236545",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 3,
    "k": 4,
    "mode": "cluster",
    "twist": "aligned",
    "n": 80,
    "K": 4100,
    "pinned": 80,
    "signatures": 22,
    "exclusive": 0,
    "checks": 6400,
    "gcd": "2",
    "radius2": "112629982663705",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 3,
    "k": 4,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 80,
    "K": 2817,
    "pinned": 80,
    "signatures": 42,
    "exclusive": 80,
    "checks": 6400,
    "gcd": "2",
    "radius2": "112629982663705",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 3,
    "k": 4,
    "mode": "spread",
    "twist": "aligned",
    "n": 80,
    "K": 4099,
    "pinned": 80,
    "signatures": 42,
    "exclusive": 40,
    "checks": 6400,
    "gcd": "2",
    "radius2": "112629982663705",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 3,
    "k": 4,
    "mode": "spread",
    "twist": "conjugated",
    "n": 80,
    "K": 2745,
    "pinned": 80,
    "signatures": 42,
    "exclusive": 80,
    "checks": 6400,
    "gcd": "2",
    "radius2": "112629982663705",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 4,
    "k": 5,
    "mode": "cluster",
    "twist": "aligned",
    "n": 75,
    "K": 3675,
    "pinned": 75,
    "signatures": 22,
    "exclusive": 0,
    "checks": 5625,
    "gcd": "2",
    "radius2": "3883792505645",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 4,
    "k": 5,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 75,
    "K": 2415,
    "pinned": 75,
    "signatures": 57,
    "exclusive": 75,
    "checks": 5625,
    "gcd": "2",
    "radius2": "3883792505645",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 4,
    "k": 5,
    "mode": "spread",
    "twist": "aligned",
    "n": 75,
    "K": 3843,
    "pinned": 75,
    "signatures": 57,
    "exclusive": 30,
    "checks": 5625,
    "gcd": "2",
    "radius2": "3883792505645",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 6,
    "r": 4,
    "k": 5,
    "mode": "spread",
    "twist": "conjugated",
    "n": 75,
    "K": 2512,
    "pinned": 75,
    "signatures": 57,
    "exclusive": 75,
    "checks": 5625,
    "gcd": "2",
    "radius2": "3883792505645",
    "period": "352783405",
    "primitive_subperiod": true
  },
  {
    "g": 7,
    "r": 4,
    "k": 5,
    "mode": "cluster",
    "twist": "aligned",
    "n": 175,
    "K": 21375,
    "pinned": 175,
    "signatures": 29,
    "exclusive": 0,
    "checks": 30625,
    "gcd": "2",
    "radius2": "49592146504581005",
    "period": "39864524765",
    "primitive_subperiod": true
  },
  {
    "g": 7,
    "r": 4,
    "k": 5,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 175,
    "K": 13575,
    "pinned": 175,
    "signatures": 99,
    "exclusive": 175,
    "checks": 30625,
    "gcd": "2",
    "radius2": "49592146504581005",
    "period": "39864524765",
    "primitive_subperiod": true
  },
  {
    "g": 7,
    "r": 4,
    "k": 5,
    "mode": "spread",
    "twist": "aligned",
    "n": 175,
    "K": 22245,
    "pinned": 175,
    "signatures": 99,
    "exclusive": 70,
    "checks": 30625,
    "gcd": "2",
    "radius2": "49592146504581005",
    "period": "39864524765",
    "primitive_subperiod": true
  },
  {
    "g": 7,
    "r": 4,
    "k": 5,
    "mode": "spread",
    "twist": "conjugated",
    "n": 175,
    "K": 13807,
    "pinned": 175,
    "signatures": 99,
    "exclusive": 175,
    "checks": 30625,
    "gcd": "2",
    "radius2": "49592146504581005",
    "period": "39864524765",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 5,
    "k": 6,
    "mode": "cluster",
    "twist": "aligned",
    "n": 336,
    "K": 83505,
    "pinned": 336,
    "signatures": 37,
    "exclusive": 0,
    "checks": 112896,
    "gcd": "2",
    "radius2": "9215792056876048345",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 5,
    "k": 6,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 336,
    "K": 49762,
    "pinned": 336,
    "signatures": 219,
    "exclusive": 336,
    "checks": 112896,
    "gcd": "2",
    "radius2": "9215792056876048345",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 5,
    "k": 6,
    "mode": "spread",
    "twist": "aligned",
    "n": 336,
    "K": 86615,
    "pinned": 336,
    "signatures": 219,
    "exclusive": 112,
    "checks": 112896,
    "gcd": "2",
    "radius2": "9215792056876048345",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 5,
    "k": 6,
    "mode": "spread",
    "twist": "conjugated",
    "n": 336,
    "K": 52222,
    "pinned": 336,
    "signatures": 219,
    "exclusive": 336,
    "checks": 112896,
    "gcd": "2",
    "radius2": "9215792056876048345",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 6,
    "k": 7,
    "mode": "cluster",
    "twist": "aligned",
    "n": 196,
    "K": 28195,
    "pinned": 196,
    "signatures": 37,
    "exclusive": 0,
    "checks": 38416,
    "gcd": "2",
    "radius2": "84548550980514205",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 6,
    "k": 7,
    "mode": "cluster",
    "twist": "conjugated",
    "n": 196,
    "K": 16366,
    "pinned": 196,
    "signatures": 238,
    "exclusive": 196,
    "checks": 38416,
    "gcd": "2",
    "radius2": "84548550980514205",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 6,
    "k": 7,
    "mode": "spread",
    "twist": "aligned",
    "n": 196,
    "K": 27679,
    "pinned": 196,
    "signatures": 247,
    "exclusive": 112,
    "checks": 38416,
    "gcd": "2",
    "radius2": "84548550980514205",
    "period": "5461439892805",
    "primitive_subperiod": true
  },
  {
    "g": 8,
    "r": 6,
    "k": 7,
    "mode": "spread",
    "twist": "conjugated",
    "n": 196,
    "K": 17415,
    "pinned": 196,
    "signatures": 247,
    "exclusive": 196,
    "checks": 38416,
    "gcd": "2",
    "radius2": "84548550980514205",
    "period": "5461439892805",
    "primitive_subperiod": true
  }
];
const actual=experiment(); if(JSON.stringify(actual)!==JSON.stringify(expected)) throw Error('replay mismatch'); console.log(JSON.stringify(actual,null,2));
