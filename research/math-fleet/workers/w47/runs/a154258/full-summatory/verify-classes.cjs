function verifyClassCounts(rows) {
  const P=5040, all=(1n<<BigInt(P))-1n;
  const primes=[2,3,5,7,11,13,17,19,...rows[0].chain.map(c=>c.p)];
  const ring=[];
  for(const p of primes){
    const linear=[], forbidden=Array(p).fill(0n);
    let a=0,b=1;
    for(let t=0;t<P;t++){
      linear.push(a);
      forbidden[a*a%p]|=1n<<BigInt(t);
      const z=(a+b)%p; a=b; b=z;
    }
    if(a!==0 || b!==1)throw Error("period failure "+p);
    ring.push({p,linear,forbidden});
  }
  let oddFibMask=0n;
  for(let t=0;t<P;t++)if(t%3!==0)oddFibMask|=1n<<BigInt(t);
  const modulus=primes.reduce((a,p)=>a*BigInt(p),1n), phi=primes.reduce((a,p)=>a*BigInt(p-1),1n);
  const answer=[];
  for(const row of rows){
    if(BigInt(row.modulus)!==modulus || BigInt(row.totient)!==phi)throw Error("incorrect product");
    const a=BigInt(row.residue), residues=primes.map(p=>Number(a%BigInt(p)));
    let pairs=0;
    const blocks=[];
    for(let s=0;s<P;s++){
      let allowed=(s%3===0)?oddFibMask:all;
      for(let j=0;j<primes.length;j++){
        const {p,linear,forbidden}=ring[j];
        const need=(p+residues[j]-linear[s])%p;
        allowed &= ~forbidden[need];
      }
      const count=allowed.toString(2).replace(/0/g,"").length;
      pairs+=count;
      if(s%120===0)blocks.push(0);
      blocks[blocks.length-1]+=count;
    }
    if(pairs!==row.surviving)throw Error("independent residue count mismatch");
    if(modulus*BigInt(pairs)*BigInt(row.denominator)!==2n*phi*BigInt(P)**2n*BigInt(row.numerator))throw Error("wrong coefficient");
    answer.push({residue:row.residue,completePeriods:P,phasePairs:P*P,admissible:pairs,blocks});
  }
  return answer;
}

const fs = require('node:fs');
console.log(JSON.stringify(verifyClassCounts(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
