import {readFileSync} from 'node:fs';
export function combinedCoverage(parent, selected, cut=1000000) {
  const matches=parent.slice(parent.lastIndexOf('def H2 : Prop :=')).match(/\(\[\(11,1594\)(.*?)\] : List \(ℕ × ℕ\)\)/s);
  const masks=Object.fromEntries(Array.from(matches[0].matchAll(/\((\d+),(\d+)\)/g),x=>[x[1],BigInt(x[2])]));
  const max=Math.max(127,...selected), sieve=new Uint8Array(cut+1), primes=[];
  for(let i=2;i<=cut;i++) if(!sieve[i]){
    if(i>max)primes.push(i);
    if(i*i<=cut)for(let j=i*i;j<=cut;j+=i)sieve[j]=1;
  }
  const gcd=(a,b)=>b?gcd(b,a%b):a, R=10n**30n, up=(a,b)=>(a+b-1n)/b;
  let jointP=R,jointI=R;
  const rows=[];
  for(const m of selected) {
    if(m%5!==4||sieve[m])throw Error('bad offset');
    const inv=new Uint32Array(m), weightsP=Array(m).fill(R),weightsI=Array(m).fill(R);
    inv[1]=1;for(let a=2;a<m;a++)inv[a]=(m-Math.floor(m/a)*inv[m%a]%m)%m;
    for(const q of primes){
      const a=q%m, t=BigInt(q);
      weightsP[a]=up(weightsP[a]*(t-2n),t-1n);
      weightsI[a]=up(weightsI[a]*(t-1n),t);
    }
    const u=gcd(55692,(m+1)/5), divs=Array.from({length:u},(_,i)=>i+1).filter(t=>u%t===0);
    const marked=new Uint32Array(m);let token=0, sumP=0n,sumI=0n,count=0,coveredWithoutDivisors=0;
    for(let r=1;r<m;r++){
      if(masks[m]!==undefined && !(masks[m]>>BigInt(r)&1n))continue;
      count++;
      const n=r*inv[5*u%m]%m;
      let prodP=R,prodI=R,baseCovered=false;
      for(let d=1;d<m;d++){
        const e=n*inv[d]%m;const vals=[];token++;
        for(const v of [1,d,e,n])for(const t of divs){const z=v*t%m;marked[z]=token;vals.push(z);}
        const yes=vals.some(v=>marked[(m-v)%m]===token||marked[(m-r*v%m)%m]===token);
        if(yes&&d===1){baseCovered=true;break;}
        if(yes){prodP=up(prodP*weightsP[d],R);prodI=up(prodI*weightsI[d],R);}
      }
      if(baseCovered){coveredWithoutDivisors++;continue;}
      sumP+=prodP;sumI+=prodI;
    }
    const meanP=up(sumP,BigInt(count));
    const meanI=masks[m]!==undefined?up(sumI,BigInt(count)):up(sumI+R,BigInt(count+1));
    jointP=up(jointP*meanP,R);jointI=up(jointI*meanI,R);
    rows.push({m,u,prime_candidate_classes:count,always_covered_classes:coveredWithoutDivisors,mean_prime_upper:String(meanP),mean_integer_upper:String(meanI),joint_prime_upper:String(jointP),joint_integer_upper:String(jointI)});
  }
  return {cut,offset_cutoff:max,first_examined_prime:primes[0],prime_count:primes.length,scale:String(R),offsets:selected,details:rows,joint_prime_upper:String(jointP),joint_integer_upper:String(jointI)};
}
if(import.meta.url==='file://'+process.argv[1]) {
 const offsets=[19,29,59,79,89,109,139,149,179,199,229,239,269,349,359,379,389,409,419,439,449,479,499,509,569,599,619,659,709,719,739,769,809,829,839];
 console.log(JSON.stringify(combinedCoverage(readFileSync(process.argv[2],'utf8'),offsets),null,2));
}
