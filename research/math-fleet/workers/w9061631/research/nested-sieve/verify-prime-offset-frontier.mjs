function survivingPrimeAudit(lo,hi){
  if(hi>1e13 || lo<0 || lo>hi)throw Error("unsafe interval");
  const P=1260, first=Math.max(0,Math.ceil((lo-1)/P)),last=Math.floor((hi-1)/P);
  const primes=[],sieve=new Uint8Array(Math.floor(Math.sqrt(hi))+1);
  for(let q=2;q<sieve.length;q++)if(!sieve[q]){primes.push(q);for(let k=q*q;k<sieve.length;k+=q)sieve[k]=1;}
  function inv(a,q){let r=q,rr=a%q,x=0,xx=1;while(rr){const k=Math.floor(r/rr);[r,rr]=[rr,r-k*rr];[x,xx]=[xx,x-k*xx];}return (x%q+q)%q;}
  const roots=primes.filter(q=>P%q!==0).map(q=>[q,(q-inv(P,q))%q]);
  const hist=[{},{}],max=[null,null];let count=0,offsets=0;
  const records=[];
  function factors(x){const fs=[];for(const q of primes){if(q*q>x)break;if(x%q===0){let e=0;do{x/=q;e++;}while(x%q===0);fs.push([q,e]);}}if(x>1)fs.push([x,1]);return fs;}
  for(let a=first;a<=last;a+=100000) {
    const b=Math.min(a+100000,last+1),composite=new Uint8Array(b-a);
    for(const [q,z] of roots) {
      if(q*q>P*(b-1)+1)break;
      let k=a+((z-a)%q+q)%q;
      if(P*k+1===q)k+=q;
      for(;k<b;k+=q)composite[k-a]=1;
    }
    for(let k=a;k<b;k++){if(composite[k-a]||k===0)continue;
      const n=P*k+1;count++;let hit=[null,null];
      for(let f=4;!hit[0]||!hit[1];f+=5) {
        if(f>500)throw Error("offset larger than 500 at "+n);
        offsets++;const x=(n+f)/5,ds=[1];
        for(const [q,e] of factors(x)){const sz=ds.length;let pw=1;for(let l=1;l<=e;l++){pw*=q;for(let h=0;h<sz;h++)ds.push(ds[h]*pw);}}
        const reps=new Map();for(const d of ds) reps.set(d%f,d);
        for(const v of ds)for(let j=0;j<2;j++)if(!hit[j]){
          const u=reps.get((f-((j?n%f:1)*(v%f))%f)%f);
          if(u!==undefined){
            if(x%u||x%v||(BigInt(u)+BigInt(j?n:1)*BigInt(v))%BigInt(f)!==0n)throw Error("bad witness");
            hit[j]=[n,x,f,u,v];
          }
        }
      }
      for(let j=0;j<2;j++){
        const f=hit[j][2];hist[j][f]=(hist[j][f]||0)+1;
        if(!max[j]||f>max[j][2])max[j]=hit[j];
        if(f>49) records.push([j,...hit[j]]);
      }
    }
  }
  return {lo,hi,P,first,last,primes:count,offsets,histogram:hist,maximum:max,allOffsetsAbove49:records};
}
const lo=Number(process.argv[2]||1),hi=Number(process.argv[3]||1000000000);
console.log(JSON.stringify(survivingPrimeAudit(lo,hi),null,2));
