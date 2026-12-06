// Bound the concentration at every true residue by its 20-bit bin.
const prime=50023002657441668505734051281798632006164815525563108785740688607215220816049385513420452786904754250297381898342562475311659851996080980941281231807930745342088837303971841n;
const T=4096, orbit=2048, bits=20, mask=(1<<bits)-1;
function measure(){
 const fib=[0n,1n];
 while(fib.length<T+2)fib.push((fib.at(-1)+fib.at(-2))%prime);
 if(fib[T]!==0n||fib[T+1]!==1n)throw Error('state period');
 // Since gcd(3,2048)=1, taking even indices in steps of six with any
 // even offset visits exactly the 2048 even classes modulo 4096.
 const ord=Array.from({length:orbit},(_,i)=>fib[2*i]);
 const sq=ord.map(x=>x*x%prime).sort((a,b)=>a<b?-1:a>b?1:0);
 const mod=BigInt(mask), sub=Number(prime&mod), bins=new Uint32Array(mask+1);
 const low=sq.map(x=>Number(x&mod));
 for(const x of ord){
  let l=0,h=orbit;
  while(l<h){const m=(l+h)>>>1;if(sq[m]<prime-x)l=m+1;else h=m}
  const a=Number(x&mod);
  for(let j=0;j<l;j++)bins[(a+low[j])&mask]++;
  for(let j=l;j<orbit;j++)bins[(a+low[j]-sub)&mask]++;
 }
 let peak=0,sum=0;
 for(const n of bins){peak=Math.max(peak,n);sum+=n}
 if(sum!==orbit*orbit)throw Error('multiplicity');
 const highest=[];for(let j=0;j<bins.length;j++)if(bins[j]===peak)highest.push(j);
 return {period:T, prime:prime.toString(),pinned_ECPP:'89e86698bf5ac05177dac38be801e0cceeb47fc9',bits,orbit,peak,highest,full_grid_count:4*sum,full_grid_cap:4*peak};
}
console.log(JSON.stringify(measure(),null,2));
