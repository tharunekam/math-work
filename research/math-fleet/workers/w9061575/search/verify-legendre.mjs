import {readFileSync} from "node:fs";

function verify(rows) {
  if (rows.length !== 86) throw new Error('expected all 86 indices');
  const cap=200000;
  // This independent reference uses Euler's linear sieve only for the small prefix.
  const least=new Uint32Array(cap+1), prefix=new Uint32Array(cap+1), primes=[];
  for(let n=2;n<=cap;n++){
    if(!least[n]){least[n]=n;primes.push(n);}
    for(const p of primes){if(p>least[n] || n*p>cap)break;least[n*p]=p;}
    prefix[n]=primes.length;
  }
  const wheel=[0];for(let n=1;n<=2310;n++)wheel.push(wheel[n-1]+Number([2,3,5,7,11].every(p=>n%p)));
  let nodes=0;
  function phi(x,a){
    nodes++;
    if(a===5)return Math.floor(x/2310)*480+wheel[x%2310];
    const p=primes[a-1];
    if(x===0)return 0;
    if(x<=p)return 1;
    if(x<cap && x<=p*p)return prefix[x]+1-a;
    return phi(x,a-1)-phi(Math.floor(x/p),a-1);
  }
  const seen=new Map();
  function certify(x,rank){
    if(seen.has(x)){if(seen.get(x)!==rank)throw new Error('inconsistent rank');return;}
    const a=prefix[Math.floor(Math.sqrt(x))];
    for(let i=0;i<a;i++)if(x%primes[i]===0)throw new Error('nonprime candidate '+x);
    const count=x<cap?prefix[x]:phi(x,a)+a-1;
    if(count!==rank)throw new Error('prime rank discrepancy at '+x);
    seen.set(x,rank);
  }
  rows.forEach(({n,k,i,j,p,q,s},index)=>{
    if(n!==index+1||k<1||i<1||i>=j||s+2!==p*q)throw new Error('malformed witness for '+n);
    certify(p,i*n);certify(q,j*n);certify(s,k*n);
  });
  return {range:[1,86],rows:rows.length,distinct_prime_ranks:seen.size,
    directly_sieved_prime_ranks:[...seen.keys()].filter(x=>x<cap).length,
    legendre_prime_ranks:[...seen.keys()].filter(x=>x>=cap).length,
    phi_nodes:nodes,largest_prime:Math.max(...seen.keys()),status:'PASS'};
}

const input=new URL("./witnesses.json",import.meta.url);
console.log(JSON.stringify(verify(JSON.parse(readFileSync(input,"utf8"))),null,2));
