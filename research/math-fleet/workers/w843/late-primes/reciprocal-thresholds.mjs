function thresholds() {
 const cuts=[61,67,71,73,79,251,1000,10000,100000,1000000], limit=cuts.at(-1),S=10**12;
 const composite=new Uint8Array(limit+1),primes=[];
 for(let p=2;p<=limit;p++){if(composite[p])continue;primes.push(p);if(p*p<=limit)for(let k=p*p;k<=limit;k+=p)composite[k]=1;}
 const rows=[];
 for(const n of cuts){
   const P=primes.filter(p=>p<=n);let lo=0,hi=0;
   for(const p of P){lo+=Math.floor(S/p);hi+=Math.ceil(S/p);}
   let k=0,prior=lo;
   while(hi>=S){if(lo<S)throw Error('increase denominator');prior=lo;const p=P[k++];lo-=Math.floor(S/p);hi-=Math.ceil(S/p);}
   if(!(k>0&&prior>=S&&hi<S))throw Error('ambiguous');
   rows.push({cutoff:n,prime_count:P.length,minimum_fixed:k,last_initial_prime:P[k-1],
   prior_lower:prior,remainder_lower:lo,remainder_upper:hi});
 }
 return {scale:S,rows};
}
process.stdout.write(JSON.stringify(thresholds(), null, 2) + "\n");
