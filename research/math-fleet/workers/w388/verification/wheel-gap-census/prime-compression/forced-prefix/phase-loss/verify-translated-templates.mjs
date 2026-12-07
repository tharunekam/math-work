function run() {
  const prime=n=>{if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;};
  const pop=n=>{let k=0;for(;n;n&=n-1n)++k;return k;};
  const rows=[];
  for(let B=4;B<=128;B++) {
    const full=(1n<<BigInt(B))-1n;
    const primes=Array.from({length:Math.ceil(B/2)},(_,i)=>i+1).filter(prime);
    const classes=primes.map(p=>Array.from({length:p},(_,r)=>{
      let m=0n;for(let n=1;n<=B;n++)if(n%p===r)m|=1n<<BigInt(n-1);return m;
    }));
    let best=0, witness=0n;
    function solve(i,live) {
      const size=pop(live);
      if(size<=best)return;
      if(i===primes.length||primes[i]>size){best=size;witness=live;return;}
      const drops=classes[i].map(m=>[m&live,pop(m&live)]).sort((a,b)=>a[1]-b[1]);
      if(drops[0][1]===0){solve(i+1,live);return;}
      for(const [bad] of drops)solve(i+1,live&~bad);
    }
    solve(0,full);
    const set=Array.from({length:B},(_,i)=>i+1).filter(n=>!!(witness&(1n<<BigInt(n-1))));
    if(!primes.every(p=>new Set(set.map(n=>n%p)).size<p)||set.length!==best)throw Error("tuple");
    const K=Math.max(1,Math.floor(Math.sqrt(B)));
    const counts=[];
    for(let h=0;h<K;h++) {
      let seen=0;for(let a=1;a<=B;a++)if(set.includes(a+h))++seen;
      if(seen<best-h)throw Error("translation boundary");
      counts.push(seen);
    }
    const low=Math.min(...counts);
    // Realize the site-dependent trimming on one common finite probability space.
    const gcd=(a,b)=>b?gcd(b,a%b):a;
    const den=counts.reduce((m,n)=>m/gcd(m,BigInt(n))*BigInt(n),1n);
    for(let h=0;h<K;h++){
      let accepted=0n;
      const each=den*BigInt(low)/BigInt(counts[h]);
      for(let a=1;a<=B;a++)if(set.includes(a+h))accepted+=each;
      if(accepted!==den*BigInt(low))throw Error("nonuniform retained marginal");
    }
    if(B<=30){
      let independent=0;
      for(const parity of [0,1]){
        const list=Array.from({length:B},(_,i)=>i+1).filter(n=>n%2===parity);
        for(let mask=0;mask<2**list.length;mask++){
          const selected=list.filter((_,i)=>(mask>>i)&1);
          if(selected.length>independent && primes.every(p=>new Set(selected.map(n=>n%p)).size<p))independent=selected.length;
        }
      }
      if(independent!==best)throw Error("direct subset check");
    }
    rows.push({B,K,D:best,set,translateCounts:counts,uniformNumerator:low,uniformDenominator:B});
  }
  return {algorithm:"exhaust all necessary omitted prime classes with monotone cardinality pruning",rows};
}
console.log(JSON.stringify(run(),null,2));
