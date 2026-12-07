import {readFileSync} from "node:fs";

function audit(source) {
  const literal=/^def bits : ℕ := (0x[0-9a-f]+)$/m.exec(source)[1],bits=BigInt(literal);
  const pageSection=source.split("private def coarsePage")[1].split("def coarse (")[0];
  const pages=[...pageSection.matchAll(/0x([0-9a-f]+)/g)].map(m=>BigInt(m[0]));
  if(pages.length!==49)throw Error("incorrect page count");
  const packed=n=>Number((pages[Math.floor(n/64)]>>BigInt(15*(n%64)))&32767n);
  const bytes=new Uint8Array(25001);
  for(let q=0;q<bytes.length;q++)bytes[q]=Number((bits>>BigInt(8*q))&255n);
  const pop=Array.from({length:256},(_,n)=>n.toString(2).replace(/0/g,"").length);
  const composite=new Uint8Array(200001);composite[0]=1;composite[1]=1;
  for(let p=2;p*p<=200000;p++)if(!composite[p])for(let j=p*p;j<=200000;j+=p)composite[j]=1;
  let count=0;
  for(let n=0;n<=200000;n++) {
    const q=Math.floor(n/8),block=Math.floor(q/8);
    let rank=packed(block);
    for(let j=8*block;j<q;j++)rank+=pop[bytes[j]];
    rank+=pop[bytes[q]&((1<<(n%8))-1)];
    if(rank!==count || ((bytes[q]>>(n%8))&1)!==1-composite[n])throw Error("independent sieve disagreement at n="+n);
    count+=1-composite[n];
  }
  return {sieve_primes:count,strict_ranks_checked:200001,byte_bases:25001,
    coarse_bases:3126,coarse_transitions:3125,rank_pages:49,status:"PASS"};
}

const source=readFileSync(new URL("../legendre/CoarseData.lean",import.meta.url),"utf8");
console.log(JSON.stringify(audit(source),null,2));
