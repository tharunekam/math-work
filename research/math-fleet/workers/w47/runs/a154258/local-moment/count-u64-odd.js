"use strict";
const limit=(1n<<64n)-1n;
const bases = [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
const small = [41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n,101n,103n,107n,109n,113n,127n,131n];
function power(a,e,n) {
  let x=1n;
  while(e>0n) {
    if(e&1n) x=(x*a)%n;
    e >>= 1n;
    if(e>0n) a=(a*a)%n;
  }
  return x;
}
function prime(n) {
  if(n<2n || n>limit) return false;
  for(const p of bases) if(n%p===0n) return n===p;
  for(const p of small) if(n%p===0n) return n===p;
  let d=n-1n, s=0;
  while(!(d&1n)) {d >>= 1n; ++s;}
  for(const a of bases) {
    let x=power(a,d,n);
    if(x===1n || x===n-1n) continue;
    let pass=false;
    for(let j=1;j<s;++j) {
      x=(x*x)%n;
      if(x===n-1n) {pass=true;break;}
    }
    if(!pass) return false;
  }
  return true;
}

function counts(residue,modulus) {
  const f=[0n,1n];
  while(f.at(-1)<=limit)f.push(f.at(-1)+f.at(-2));
  const groups=new Map();
  for(let s=2;s<f.length;s++)for(let t=2;t<f.length;t++){
    const z=f[s]+f[t]**2n;
    if(z>limit-3n||(!(f[s]%2n)&&!(f[t]%2n))||z%2n===residue%2n)continue;
    if(!groups.has(z))groups.set(z,[]);
    groups.get(z).push([s,t]);
  }
  const order=Array.from(groups.keys()).sort((a,b)=>a<b?-1:1),data=[];
  const last=(limit-residue)/modulus;
  for(let k=0n;k<=last;k++){
    const n=residue+modulus*k;let pairs=0,primes=0;
    for(const z of order){
      if(z>n-3n)break;
      if(prime(n-z)){primes++;pairs+=groups.get(z).length;}
    }
    data.push([Number(k),pairs,primes]);
  }
  function extrema(column){
    let min=Infinity,max=0;const minima=[];
    for(const [i,...xs] of data){
      const v=xs[column];if(v<min){min=v;minima.length=0;}
      if(v===min)minima.push((residue+modulus*BigInt(i)).toString());
      if(max<v)max=v;
    }
    return {min,max,minima};
  }
  return {residue:residue.toString(),modulus:modulus.toString(),upper:limit.toString(),inputs:data.length,
    ordered_triples:extrema(0),distinct_primes:extrema(1),rows:data};
}

if(require.main===module)console.log(JSON.stringify(counts(30463167860688291n,53671391082218910n),null,2));
