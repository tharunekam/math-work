const {classPop,packedPop,simplePrimes,resetMasks}=require("./benchmark.cjs");
const profile=require("./profile-registered-queries.json");
function physicalSlice(r, primes) {
  const {A,S,p,l,h,n}=r;
  const words=new Uint32Array(Math.ceil(S/32)).fill(0xffffffff);
  for(const q of primes){if(q>=p)break;if(q===2)continue;
    const first=((q-(2*A+1)%q)*((q+1)/2))%q;
    for(let i=first;i<S;i+=q)words[i>>>5]&=~(1<<(i&31));
  }
  let pc=0;const hex=[];
  for(let i=Math.ceil(n/32)-1;i>=0;i--){
    const off=l+(i<<5), k=off>>>5, sh=off&31;
    let word=words[k]>>>sh;
    if(sh)word|=(words[k+1]||0)<<(32-sh);
    if(i===Math.ceil(n/32)-1 && n%32)word&=0xffffffff>>>(32-n%32);
    let y=word>>>0;while(y){y=(y&(y-1))>>>0;pc++}
    hex.push((word>>>0).toString(16).padStart(8,"0"));
  }
  return {proofCount:pc,x:BigInt("0x"+(hex.join("")||"0")),n};
}
function sample(profile){
  const primes=simplePrimes(2341),out=[];
  for(const g of profile.groups.filter(x=>x.calls)){
    const words=g.examples.map(r=>physicalSlice(r,primes));
    for(const r of words)if(classPop(r.x,r.n)!==r.proofCount||packedPop(r.x,r.n)!==r.proofCount)throw Error("physical slice disagrees");
    const fields={};
    for(const[n,f,cold] of [["donor",classPop,false],["packed",packedPop,false],["donor_cold",classPop,true],["packed_cold",packedPop,true]]){
      let checksum=0;const start=Date.now();for(let j=0;j<160;j++)for(const r of words){if(cold)resetMasks(f);checksum+=f(r.x,r.n)}
      fields[n]={ms:Date.now()-start,calls:160*words.length,checksum};
    }
    out.push({limit:g.limit,total_actual_calls:g.calls,actual_bits:g.bits,control_popcounts:words.map(x=>x.proofCount),fields});
  }
  return out;
}

console.log(JSON.stringify(sample(profile),null,2));
