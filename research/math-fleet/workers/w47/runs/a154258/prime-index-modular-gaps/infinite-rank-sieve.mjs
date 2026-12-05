// Exact finite replay for the infinite sieve in INFINITE-RANK-SIEVE.md.
function isPrime(n) {
  if(n<2) return false;
  for(let d=2;d*d<=n;d++) if(n%d===0) return false;
  return true;
}
function fib(n,m=0n) {
  let x=0n,y=1n;
  const norm=v=>m?(v%m+m)%m:v;
  for(const k of BigInt(n).toString(2)) {
    const a=norm(x*(2n*y-x)), b=norm(x*x+y*y);
    [x,y]=k==='1'?[b,norm(a+b)]:[a,b];
  }
  return x;
}
function check(p,message){if(!p)throw new Error(message);}
function next(lower) {
  for(let l=lower+(1-lower%2);;l+=2) {
    if(!isPrime(l))continue;
    for(const b of [2*l-1,2*l+1]) if(isPrime(b)&&fib(2*l,BigInt(b))===0n)return {l,b};
  }
}
function positiveMod(n,m){return (n%m+m)%m;}
function run() {
  const S=[{l:7,b:13}];
  S.push(next(S.at(-1).l**3));S.push(next(S.at(-1).l**3));
  const floor=2n**100000n;
  for(const {l,b} of S) check(isPrime(l)&&isPrime(b)&&fib(2*l,BigInt(b))===0n,'rank block failed');
  const reference=[];
  for(const X of [40,80,160,320])for(const t of [2,11,35])for(const odd of [0,1]) {
    const n=2n**BigInt(24*X)+BigInt(odd);
    const sq=fib(t)**2n, a=positiveMod(n-sq-1n,2n)===0n?3:4;
    const finite=new Array(S.length).fill(0), bad=new Array(S.length).fill(0);
    let seen=new Set(),pass=0;
    for(let j=0;j<X;j++) {
      const residual=n-fib(a+12*j)-sq;
      check(residual>0n&&residual%2n===1n&&residual*residual<floor,'positive, odd, height');
      check(!seen.has(residual.toString()),'duplicate residual');
      seen.add(residual.toString());
      const flags=S.map(({b})=>residual%BigInt(b)===0n);
      if(flags.every(x=>!x))pass++;
      flags.forEach((v,k)=>{if(v)bad[k]++;});
    }
    for(let k=0;k<2;k++) {
      const {l,b}=S[k];
      const mb=BigInt(b);
      for(let j=0;j<l;j++)if(positiveMod(n-fib(a+12*j,mb)-sq,mb)===0n)finite[k]++;
      check(finite[k]<=2,'two-root bound');
    }
    reference.push({log2_scale:24*X,target_parity:odd,squared_index:t,ordinary_start:a,indices:X,
      passes_all_infinite_blocks:pass,failed_by_explicit_block:bad,first_two_local_exclusions:finite.slice(0,2)});
  }
  return {blocks:S,future_rank_indices_strictly_above:'2^100000',samples:reference};
}

console.log(JSON.stringify(run(),null,2));
