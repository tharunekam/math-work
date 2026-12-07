import {readFileSync} from 'node:fs';
function replay(q){
 const fam=[[740n,136n,199n,2391n],[35730n,12460n,83338n,83339n]];
 const pow=(e,m)=>{let out=1n;for(const bit of e.toString(2))out=out*out*(bit==='1'?10n:1n)%m;return out;};
 const start=BigInt(q.start),step=BigInt(q.step),seen=new Set(),counts=[Array(q.window).fill(0),Array(q.window).fill(0)];let checks=0;
 if(start<2n||step<1n||q.certificate.length!==2*q.window*q.perSite)throw Error('parameters');
 for(const [A,k,u,D] of fam)if((A*pow(k,D)+1n)%D||pow(u,D)!==1n)throw Error('integrality');
 for(const row of q.certificate){const P=row.prime,p=BigInt(P);
  if(!Number.isInteger(P)||P<2||seen.has(P))throw Error('distinctness');seen.add(P);
  for(let i=2;i*i<=P;i++)if(P%i===0)throw Error('nonprime');
  for(let f=0;f<2;f++){
   const [A,k,u,D]=fam[f];if(D%p===0n||10n%p===0n||pow(u*step,p)!==1n)throw Error('period');
   let residue=A*pow(k+u*start,p)%p;const increment=pow(u,p);
   for(let j=0;j<q.window;j++){
    if((residue===p-1n)!==(f===row.family&&j===row.offset))throw Error('privacy');
    checks++;residue=residue*increment%p;
   }
  }
  const [A,k,u,D]=fam[row.family];if((A*pow(k+u*(start+BigInt(row.offset)),D*p)+1n)%(D*p))throw Error('quotient divisor');
  counts[row.family][row.offset]++;
 }
 if(counts.some(c=>c.some(v=>v!==q.perSite)))throw Error('replicate count');
 return {sites:2*q.window,primes:seen.size,prime_site_checks:checks,initial_digits:q.start.length,period_digits:q.step.length,largest_prime:Math.max(...seen)};
}
console.log(JSON.stringify(replay(JSON.parse(readFileSync(process.argv[2],'utf8')))));
