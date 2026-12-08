const templates=[
  {
    "q": 4,
    "r": 4,
    "k": 5,
    "C": 96,
    "orbits": "0004 0022 0031 0103 0202 1111"
  },
  {
    "q": 6,
    "r": 4,
    "k": 7,
    "C": 138,
    "orbits": "000004 000013 000202 002101"
  },
  {
    "q": 5,
    "r": 5,
    "k": 6,
    "C": 1030,
    "orbits": "00005 00014 00023 00032 00041 00203 00221 00311 00401 01103 01121 01202"
  },
  {
    "q": 6,
    "r": 5,
    "k": 7,
    "C": 1146,
    "orbits": "000005 000014 000023 000032 000041 000212 000302 001202 002003 010103 010121"
  },
  {
    "q": 6,
    "r": 6,
    "k": 7,
    "C": 13224,
    "orbits": "000006 000015 000024 000033 000042 000051 000204 000222 000303 000402 001005 001014 001023 001131 001203 001302 001311 002004 002013 002031 002103 002112 003021 003201 004101 010104 010122 010212 010221 011103 012021 020202 111111"
  }
];
function check(ok,msg){if(!ok)throw Error(msg)}
function* comp(n,q){if(q===1){yield [n];return}for(let i=0;i<=n;i++)for(const t of comp(n-i,q-1))yield [i,...t]}
function canon(a){let s=a.join(""),best=s;for(let i=1;i<s.length;i++){let z=s.slice(i)+s.slice(0,i);if(z<best)best=z}return best}
function fact(n){let v=1;for(let i=2;i<=n;i++)v*=i;return v}
function run(){let out=[];for(const {q,r,k,C,orbits} of templates){let set=new Set(orbits.split(" "));for(const s of set)check(s.length===q&&[...s].reduce((n,d)=>n+Number(d),0)===r&&canon([...s])===s,"invalid orbit "+s);
let patterns=0,missingPatterns=0,weighted=0,occupancies=0,checks=0,wordMissing=0;
const aa=[...comp(r,q)],missing=[];
for(const a of aa){patterns++;if(set.has(canon(a))){missingPatterns++;missing.push(a);weighted+=fact(r)/a.reduce((p,x)=>p*fact(x),1)}}
for(const b of comp(k,q)){occupancies++;let found=false;for(const a of missing){checks++;if(a.every((x,i)=>x<=b[i])){found=true;break}}check(found,"uncovered "+[q,r,k,b])}
for(let w=0;w<q**r;w++){let a=Array(q).fill(0),t=w;for(let i=0;i<r;i++){a[t%q]++;t=Math.floor(t/q)}if(set.has(canon(a)))wordMissing++}
check(weighted===C&&wordMissing===C,"count mismatch "+[q,r,k,C,weighted,wordMissing]);out.push({q,r,k,orbits:set.size,patterns,missingPatterns,occupancies,checks,orderedWords:q**r,wordMissing,C})}
return out}
console.log(JSON.stringify(run(),null,2));
