// Exact integer checks for independent Fibonacci rank blocks.
function fib(n, m = 0n) {
  n = BigInt(n);
  const reduce = x => m ? (x % m + m) % m : x;
  let a = 0n, b = 1n;
  for (const bit of n.toString(2)) {
    const c = reduce(a * (2n*b - a)), d = reduce(a*a + b*b);
    [a, b] = bit === "0" ? [c,d] : [d,reduce(c+d)];
  }
  return a;
}
function gcd(x,y) {
  x = x<0n ? -x:x; y = y<0n ? -y:y;
  while (y) [x,y] = [y,x%y];
  return x;
}
function primes(n) {
  const a=[];
  for (let j=7; a.length<n; j++) {
    let d=2;
    for (; d*d<=j && j%d; d++);
    if (d*d>j) a.push(j);
  }
  return a;
}
function ok(test,note) { if (!test) throw new Error(note); }
function crt(h, step, r, l) {
  const m=BigInt(l);
  for(let u=0n;u<m;u++) if ((h+step*u)%m===BigInt(r)) return h+step*u;
  throw new Error("non-coprime CRT periods");
}
function block(l,r,t,a,degree=1) {
  const m=fib(2*l), sq=fib(t,m)**2n, good=[];
  const lm=BigInt(l);
  for(let j=0;j<l;j++) {
    const v=fib(BigInt(a)+12n*BigInt(j),m);
    ok(v===fib(BigInt(a)+12n*(BigInt(j)+lm),m), "period");
    if(gcd(r-v-sq,m)===1n) good.push(j);
  }
  const first=fib(l), luc=fib(l-1)+fib(l+1);
  ok(first>1n && luc>1n && first*luc===m && gcd(first,luc)===1n,"factor split");
  ok(good.length>0 && good.length<=l,"nonempty or exceeded period");
  return {l,m,power:m**BigInt(degree),good};
}
function independent(ls,r,t,a,layered=false) {
  const blocks=ls.map((l,i)=>block(l,r,t,a,layered?1+i%3:1));
  let q=1n,radicalBlocks=1n,h=0n,P=1n,G=1n;
  for(const b of blocks) {
    ok(gcd(q,b.power)===1n,"overlapping factor blocks");
    h=crt(h,P,b.good[0],b.l);
    P*=BigInt(b.l);G*=BigInt(b.good.length);q*=b.power;radicalBlocks*=b.m;
  }
  ok(h>=0n && h<P,"noncanonical CRT seed");
  ok(gcd(r-fib(BigInt(a)+12n*h,q)-fib(t,q)**2n,q)===1n,"composite-power gcd");
  const res={indices:ls,target:r.toString(),fixed_square_index:t,ordinary_start:a,
    product_period:P.toString(),ordinary_index:(BigInt(a)+12n*h).toString(),
    exact_good_per_period:G.toString(),modulus_digits:q.toString().length,
    modulus:q.toString(),guaranteed_distinct_prime_factors:2*ls.length,
    selected_local_classes:blocks.map(b=>b.good[0]),local_good_counts:blocks.map(b=>b.good.length)};
  if (P<=20000n) {
    const step=12, init=Number(a);
    let f0=fib(init,radicalBlocks),f1=fib(init+1,radicalBlocks);
    const square=fib(t,radicalBlocks)**2n;
    let verified=0n;
    for(let j=0n;j<P;j++){
      if(gcd(r-f0-square,radicalBlocks)===1n)verified++;
      for(let k=0;k<step;k++)[f0,f1]=[f1,(f0+f1)%radicalBlocks];
    }
    ok(verified===G,"exhaustive global count");
    res.exhaustive_global_count=verified.toString();
  }
  return res;
}
function results() {
 const small=[];
 for(const a of [0,1,4])for(const t of [0,4,13])for(const r of [0n,71n,19199n])
   small.push(independent([7,11,13,17],r,t,a));
 return {version:1,exhaustive_small_cases:small.map(({target,fixed_square_index,ordinary_start,product_period,exact_good_per_period,exhaustive_global_count})=>({target,fixed_square_index,ordinary_start,product_period,exact_good_per_period,exhaustive_global_count})),
   large_power_example:independent(primes(64),98765432100123456789876543210987654321n,29,2,true)};
}

console.log(JSON.stringify(results(),null,2));
