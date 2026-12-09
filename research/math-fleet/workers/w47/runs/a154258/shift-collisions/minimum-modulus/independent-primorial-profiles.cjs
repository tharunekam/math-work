// Independent complete profile reconstruction via primorial gcd stripping.
const fs=require('fs');
const audit=function(profiles){
 const {N,endpoint,cutoff,options}=profiles;
 const sieve=new Uint8Array(cutoff);const primes=[];
 for(let k=2;k<cutoff;k++){if(sieve[k])continue;primes.push(k);for(let j=k*k;j<cutoff;j+=k)sieve[j]=1}
 const fib=[0n,1n];for(let i=2;i<=2*endpoint;i++)fib.push(fib.at(-1)+fib.at(-2));
 const shifts=[9n,14n,17n,22n,30n,59n];for(let t=6;t<=endpoint;t++){shifts.push(fib[t]**2n+fib[2*t-1]);if(t%3===1)shifts.push(fib[t]**2n+fib[2*t-3])}
 if(shifts.length!==N||new Set(shifts).size!==N)throw Error("sample mismatch");
 const bits=shifts.map((_,i)=>1n<<BigInt(i));
 const small=new Set();for(const p of primes.slice(1)){const residues=Array.from({length:p},()=>[0n,0]);for(let i=0;i<N;i++){const row=residues[Number(shifts[i]%BigInt(p))];row[0]|=bits[i];row[1]++}for(const [m,n] of residues)if(n>=3)small.add(p+":"+m.toString(16))}
 const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a};
 const primorial=primes.reduce((a,p)=>a*BigInt(p),1n);
 // Use gcd with the whole primorial rather than trial division by each prime.
 let rounds=0;const remove=x=>{if(x===0n)return x;for(;;){const g=gcd(x,primorial);if(g===1n)return x;x/=g;rounds++}};
 const diff=Array.from({length:N},()=>Array(N).fill(0n));for(let i=0;i<N;i++)for(let j=0;j<i;j++){const d=shifts[i]-shifts[j];diff[i][j]=diff[j][i]=remove(d<0n?-d:d)}
 const large=new Set();let closureValues=0;let maxClosure=0;
 for(let i=0;i<N;i++){
   // Incrementally enumerate all subset gcds; include zero as empty subset.
   let closure=new Set([0n]);
   for(const d of new Set(diff[i])){if(d===0n)continue;const add=[];for(const g of closure){const h=gcd(g,d);if(h>1n&&!closure.has(h))add.push(h)}for(const h of add)closure.add(h)}
   closure.delete(0n);closureValues+=closure.size;maxClosure=Math.max(maxClosure,closure.size);
   for(const g of closure){let m=0n,count=0;for(let j=0;j<N;j++)if(diff[i][j]%g===0n){m|=bits[j];count++}if(count>=3)large.add(m.toString(16))}
 }
 const oldSmall=new Set(),oldLarge=new Set(),labels=new Set();for(const o of options){if(o.label>0){const k=o.label+":"+o.m;if(oldSmall.has(k))throw Error("duplicate small");oldSmall.add(k)}else{if(labels.has(o.label)||oldLarge.has(o.m))throw Error("duplicate large");labels.add(o.label);oldLarge.add(o.m)}}
 if(small.size!==oldSmall.size||large.size!==oldLarge.size||[...small].some(x=>!oldSmall.has(x))||[...large].some(x=>!oldLarge.has(x)))throw Error("profile mismatch");
 return {accepted:true,sample:N,primes_below_cutoff:primes.length,distinct_differences:N*(N-1)/2,primorial_division_rounds:rounds,closure_values:closureValues,maximum_anchor_closure:maxClosure,small_profiles:small.size,large_profiles:large.size,total:small.size+large.size};
};
console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2] || 'ten-factor-profiles.json','utf8'))),null,2));
