const cases = [
  {
    "k": 6,
    "r": 4,
    "q": 5,
    "cyclic": false,
    "C": 113,
    "w": [
      211,
      190,
      211,
      190,
      198
    ],
    "weighted": "180437044696",
    "patterns": "00004 00013 00031 00040 00220 00301 00400 01003 01012 02020 02200 03001 04000 10102 11110 20020 20200 22000 30001 40000"
  },
  {
    "k": 8,
    "r": 4,
    "q": 7,
    "cyclic": false,
    "C": 171,
    "w": [
      165,
      110,
      147,
      142,
      147,
      142,
      147
    ],
    "weighted": "70267249050",
    "patterns": "0000004 0000022 0000040 0000202 0000220 0000400 0002002 0002020 0002200 0004000 0020002 0020020 0020200 0022000 0040000 0110101 0200002 0200020 0200200 0202000 0220000 0400000 1000003 1000030 1000300 1003000 1030000 1300000 2001010 2200000 3000010 3001000 4000000"
  },
  {
    "k": 8,
    "r": 5,
    "q": 7,
    "cyclic": true,
    "C": 1337,
    "patterns": "0000005 0000023 0000032 0000104 0000203 0000212 0001013 0002003 0002012 0004001 0101021"
  },
  {
    "k": 8,
    "r": 6,
    "q": 7,
    "cyclic": true,
    "C": 14203,
    "patterns": "0000006 0000015 0000024 0000033 0000042 0000204 0000222 0000303 0000402 0000501 0002004 0002022 0002202 0003003 0003111 0004002 0005001 0011013 0011031 0011301 0020022 0020202 0040101 0101121 0101211 0110202"
  }
];
function replay(cases){
function* comp(n,q){if(q===1){yield [n];return}for(let i=0;i<=n;i++)for(const b of comp(n-i,q-1))yield [i,...b]}
const fac=n=>{let z=1n;for(let i=2;i<=n;i++)z*=BigInt(i);return z};
const assert=(x,s)=>{if(!x)throw Error(s)};
return cases.map(c=>{
const {k,r,q,cyclic,C,w,weighted}=c;let M=new Set;
for(const s of c.patterns.split(" ")){assert(s.length===q&&[...s].reduce((a,b)=>a+Number(b),0)===r,"bad pattern");for(let j=0;j<(cyclic?q:1);j++)M.add(s.slice(j)+s.slice(0,j))}
let aa=[...M].map(s=>[...s].map(Number));let occupancies=0,checks=0,words=0,hits=0,weightedWords=0n,multinomial=0n,weightedSum=0n;
for(const b of comp(k,q)){occupancies++;assert(aa.some(a=>{checks++;return a.every((v,i)=>v<=b[i])}),`uncovered ${b}`)}
for(const a of aa){let v=fac(r)/a.reduce((p,x)=>p*fac(x),1n);multinomial+=v;if(w)weightedSum+=v*a.reduce((p,x,i)=>p*BigInt(w[i])**BigInt(x),1n)}
for(let n=0;n<q**r;n++){words++;let x=n,a=Array(q).fill(0),wt=1n;for(let j=0;j<r;j++){let d=x%q;x=Math.floor(x/q);a[d]++;if(w)wt*=BigInt(w[d])}if(M.has(a.join(""))){hits++;weightedWords+=wt}}
assert(multinomial===BigInt(C)&&hits===C,"count mismatch");
if(w){assert(w.reduce((a,b)=>a+b,0)===1000,"weight sum");assert(weightedSum===BigInt(weighted)&&weightedWords===weightedSum,"weighted mismatch")}
return {k,r,q,cyclic,missing_patterns:aa.length,k_occupancies:occupancies,dominance_checks:checks,ordered_words:words,missing_words:hits,weighted_numerator:w?weightedSum.toString():null,weighted_denominator:w?(1000n**BigInt(r)).toString():null,balanced_density:`${q**r-C}/${q**r}`};
})}
console.log(JSON.stringify(replay(cases),null,2));
