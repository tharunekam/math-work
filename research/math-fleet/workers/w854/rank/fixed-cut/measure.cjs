"use strict";
const fs=require("node:fs"),path=require("node:path");
// Independent physical odd sieve and absolute small-rank table for the registered queries.
const measure=function(rows,cutoff) {
  const last=Math.max(...rows.map(row=>row.x));
  if (!(last < (cutoff+1)**3)) throw new Error("Cube cutoff does not cover the largest query");
  const quotient=Math.floor(last/(cutoff+1)),root=Math.floor(Math.sqrt(last));
  const limit=Math.max(quotient, root, cutoff);
  const prime=new Uint8Array(limit+1).fill(1); prime[0]=prime[1]=0;
  for(let p=2;p*p<=limit;p++) if(prime[p]) for(let n=p*p;n<=limit;n+=p) prime[n]=0;
  const pi=new Uint32Array(limit+1), primes=[];
  for(let n=1;n<=limit;n++){pi[n]=pi[n-1]+prime[n];if(prime[n]&&n<=root)primes.push(n)}
  const mask=new Uint32Array(((last>>1)>>>5)+1).fill(0xffffffff);
  const small=primes.filter(p=>p<=cutoff&&p!==2),large=primes.filter(p=>p>cutoff);
  for(const p of small)for(let i=(p-1)/2;i<=last/2;i+=p)mask[i>>>5]&=~(1<<(i&31));
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
  const order=rows.map((x,i)=>[x,i]).sort((a,b)=>a[0].x-b[0].x),cert=new Array(rows.length);
  const used=new Set();let w=0,previous=0,terms=0;
  for(const [r,i] of order){
    const stop=Math.floor((r.x+1)/2),whole=stop>>>5,len=stop&31;while(w<whole)previous+=pop(mask[w++]);
    const raw=previous+pop(mask[whole]&((1<<len)-1));
    let pairs=0,number=0,z=Math.floor(Math.sqrt(r.x));
    for(const p of large){if(p>z)break;const q=Math.floor(r.x/p);used.add(q);pairs+=pi[q]-pi[p-1];number++}
    const computed=raw+pi[cutoff]-1-pairs;
    if(computed!==r.rank)throw Error("Independent fixed-cut computation failed at "+r.x);
    terms+=number;cert[i]={x:r.x,odd_stop:stop,rough:raw,root:z,pairs,terms:number,rank:computed};
  }
  return {cutoff,prime_count:pi[cutoff],odd_sieving_primes:small.length,largest_quotient:quotient,largest:last,query_count:rows.length,term_count:terms,distinct_quotients:used.size,max_pairs:Math.max(...cert.map(x=>x.pairs)),certificate:cert}
};
const data=JSON.parse(fs.readFileSync(path.resolve(__dirname,"../meissel/all-anchors.json"),"utf8"));
const cutoff=process.argv[2]?Number(process.argv[2]):838;
console.log(JSON.stringify(measure(data.certificate.all_817,cutoff)));
