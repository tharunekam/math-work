function primeMaskReplay(first,last,cap){
  const fib=[1,2];
  while(fib.at(-1)<cap)fib.push(fib.at(-1)+fib.at(-2));
  const offsets=new Set();for(const a of fib)for(const b of fib){let d=a+b*b;if(d<=cap&&(a%2||b%2))offsets.add(d)}
  const shifts=[...offsets].sort((x,y)=>x-y);
  const primes=new Uint32Array(2+(last>>>5)).fill(0xaaaaaaaa);primes[0]&=~2;
  for(let p=3;p*p<=last;p+=2){
    if(!(primes[p>>>5]&(1<<(p&31))))continue;
    for(let n=p*p;n<=last;n+=2*p)primes[n>>>5]&=~(1<<(n&31));
  }
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24}
  const counts=new Map(),attain=new Map();let uncoveredCount=0;
  const blockSize=262144;
  for(let start=first;start<=last;start+=blockSize){
    const end=Math.min(last,start+blockSize-1),origin=start&~31,remain=new Uint32Array(1+((end-origin)>>>5)).fill(0xffffffff);
    remain[0]&=0xffffffff<<(start-origin);
    const high=(end-origin+1)&31;if(high)remain[remain.length-1]&=0xffffffff>>>(32-high);
    const work=new Uint32Array(remain.length);for(let i=0;i<work.length;i++)work[i]=i;
    let length=work.length;
    for(const d of shifts){
      const word=Math.floor((origin-d)/32),bits=((origin-d)%32+32)%32;let kept=0,added=0;
      for(let i=0;i<length;i++){
        const j=work[i],w=word+j;
        const translated=bits===0?primes[w]:((primes[w]>>>bits)|(primes[w+1]<<(32-bits)));
        const hits=remain[j]&translated;
        if(hits){
          added+=pop(hits);
          if(!attain.has(d))attain.set(d,origin+32*j+31-Math.clz32(hits&-hits));
          remain[j]^=hits;
        }
        if(remain[j])work[kept++]=j;
      }
      if(added)counts.set(d,(counts.get(d)??0)+added);
      length=kept;if(!length)break;
    }
    for(let i=0;i<length;i++)uncoveredCount+=pop(remain[work[i]]);
  }
  const histogram=[...counts].sort(([a],[b])=>a-b).map(([u,count])=>({u,count,first:attain.get(u)}));
  return {first,last,cap,eligibleShifts:shifts.length,checked:last-first+1,missing:uncoveredCount,histogram};
}
const fs=require("node:fs");
const rows=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
let first=40000001;
const verified=rows.map(doc=>{
  if(doc.first!==first||doc.last!==first+9999999||doc.cap!==1000000)throw Error("unexpected interval");
  const z=primeMaskReplay(doc.first,doc.last,doc.cap);
  const expected=doc.histogram.map(({u,count,first})=>({u,count,first}));
  if(z.missing||z.eligibleShifts!==doc.eligibleShifts||JSON.stringify(z.histogram)!==JSON.stringify(expected))
    throw Error("independent replay failed at "+doc.last);
  first=doc.last+1;
  return {first:doc.first,last:doc.last,checked:doc.checked,minimum:doc.leastUniformBudget,attainedAt:doc.extreme.first,prime:doc.attainingPrime,attainingPairs:doc.extreme,comparedBins:doc.histogram.length,missing:z.missing};
});
if(first!==100000001)throw Error("incomplete comparison");
console.log(JSON.stringify(verified,null,2));
