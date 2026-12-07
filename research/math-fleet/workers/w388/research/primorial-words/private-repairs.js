// Count fresh-prime residue assignments by inclusion-exclusion and positive recurrences.
const primes = Array.from({length:150}, (_,i)=>i+1).filter(n=>n>73 && !Array.from({length:Math.floor(Math.sqrt(n))-1},(_,j)=>j+2).some(p=>n%p===0));
function count(primes, targets, protect, upper){
  const b=targets.length, m=b+protect.length, full=(1<<b)-1;
  if(new Set(targets.concat(protect)).size!==m)throw Error('distinct labels required');
  let unrestricted=Array(1<<b).fill(0n), single=unrestricted.slice(), exact=0n, wheel=1n;
  unrestricted[0]=single[0]=1n;
  for(const q of primes){
    const d=new Set(protect.map(t=>t%q)), idx=new Map();
    targets.forEach((t,j)=>idx.set(t%q,(idx.get(t%q)||0)|(1<<j)));
    const transitions=[];
    for(let r=0;r<q;r++)if(!d.has(r))transitions.push(idx.get(r)||0);
    const generalNext=unrestricted.map(()=>0n), privateNext=single.map(()=>0n);
    for(let mask=0;mask<=full;mask++)for(const h of transitions){
      generalNext[mask|h]+=unrestricted[mask];
      if((h&(h-1))===0 && !(h&mask))privateNext[mask|h]+=single[mask];
    }
    unrestricted=generalNext;single=privateNext;wheel*=BigInt(q);
  }
  for(let mask=0;mask<=full;mask++){
    let denied=protect.slice(),power=0;
    targets.forEach((t,j)=>{if(mask&(1<<j)){denied.push(t);power++;}});
    let term=1n;
    for(const q of primes)term*=BigInt(q-new Set(denied.map(t=>t%q)).size);
    exact+=(power%2?-term:term);
  }
  if(unrestricted[full]!==exact || single[full]>exact)throw Error('incidence disagreement');
  const span=Math.max(...targets,...protect)-Math.min(...targets,...protect);
  if(span>primes[0]**2)throw Error('difference bound');
  const pairMaximum=span<primes[0]?0:1;
  let bound=1n;
  for(let j=0;j<b;j++)bound*=BigInt(Math.max(0,primes.length-pairMaximum*(m-1)-j));
  for(const q of primes)bound*=BigInt(q-m);
  if(single[full]*BigInt(upper)**BigInt(b)<bound)throw Error('private repair lower bound');
  return {targets,protect,count:exact.toString(),private_count:single[full].toString(),period:wheel.toString(),private_lower_numerator:bound.toString(),private_lower_denominator:(wheel*BigInt(upper)**BigInt(b)).toString()};
}
const tables=[];
for(const max of [109,149]){
  const pool=primes.filter(q=>q<=max);
  for(let b=1;b<=8;b++){
    const short=Array.from({length:b},(_,i)=>i+2);
    const colliding=short.map((_,i)=>1+79*i);
    const protect=[0,20,35];
    const s=count(pool,short,protect,max),c=count(pool,colliding,protect,max);
    tables.push({max,b,short:s,colliding:c});
  }
}
console.log(JSON.stringify({old:73,prime_pool:primes,windows:tables},null,2));
