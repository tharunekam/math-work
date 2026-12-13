function verify(){
  const primes=[3,5,7,11,13,17,19].map(BigInt);
  const D=primes.reduce((a,p)=>a*(p-2n),1n);
  const qs=[[2161,80,27],[2521,120,21],[3571,34,105],[4969,184,27],[5779,54,107],[6709,86,78],[9901,66,150],[10711,238,45],[13451,538,25]];
  function ok(v,m){if(!v)throw Error(m);}
  function isprime(q){for(let i=2;i*i<=q;i++)if(q%i===0)return false;return q>=2;}
  function period(q){let a=0,c=1,P=0;do{[a,c]=[c,(a+c)%q];P++;}while(a!==0||c!==1);return P;}
  for(const [q,P,J] of qs){ok(isprime(q)&&period(q)===P&&(q-1)%J===0&&(q-1)/J%P===0,"period");}
  let report={scenarios:0,classes:0,collision_classes:0,row_cs_checks:0,aggregate_cs_checks:0,exact_guard_checks:0,guard_passes:0,guard_skips:0,contraction_checks:0,tail_allocations:0,tail_avoidance_checks:0};
  for(const Y of [64,128,256])for(const T of [1,2,3,4]){
    const F=[0n,1n];for(let i=2;i<=Y;i++)F.push(F[i-1]+F[i-2]);
    const C=[1n];for(let t=1;t<=T;t++)C.push(C[t-1]*BigInt(4*t-2)/BigInt(t+1));
    let inventory=[];for(let t=1;t<=T;t++)for(let s=2;s<=Y;s++)inventory.push({s,t,z:F[s]+C[t]});
    let counts=new Map();for(const a of inventory)counts.set(a.z,(counts.get(a.z)||0)+1);
    let hs=[...counts.keys()];report.scenarios++;report.classes+=hs.length;report.collision_classes+=hs.filter(h=>counts.get(h)>1).length;
    let R=2*inventory.length+1;while(!isprime(R))R++;
    const used=new Set();
    for(const h of hs){
      const rows=Array.from({length:T},()=>[]);
      for(const a of inventory){if(a.z===h)continue;let d=h-a.z, n=D,den=1n;for(const p of primes)if(d%p===0n){n*=p-1n;den*=p-2n;}ok(n%den===0n,"scaled rational");rows[a.t-1].push({z:a.z,w:n/den});}
      const rowSq=rows.map(row=>row.reduce((s,a)=>s+a.w*a.w,0n)),maxSq=rowSq.reduce((a,c)=>a>c?a:c,0n);
      let surv=rows.flat(),M=1n,phi=1n;
      for(const [q,P,J] of qs){
        const qb=BigInt(q),hr=Number(h%qb),K=BigInt(4*(Math.floor((Y-1)/P)+1));
        let totalProt=0n;
        for(let t=0;t<T;t++){
          let subset=rows[t].filter(a=>Number(a.z%qb)===hr);
          let mass=subset.reduce((s,a)=>s+a.w,0n);
          ok(BigInt(subset.length)<=K,"Cassini period count");
          ok(mass*mass<=BigInt(subset.length)*rowSq[t],"row Cauchy");
          totalProt+=mass;report.row_cs_checks++;
        }
        const bound=BigInt(T*T)*maxSq*K;ok(totalProt*totalProt<=bound,"aggregate Cauchy");report.aggregate_cs_checks++;
        const total=surv.reduce((s,a)=>s+a.w,0n);if(!total)continue;
        let masses=new Map();for(const a of surv){let z=Number(a.z%qb);masses.set(z,(masses.get(z)||0n)+a.w);}
        let actual=masses.get(hr)||0n;ok(actual*actual<=bound,"surviving protected bound");
        report.exact_guard_checks++;
        if(16n*bound>total*total){report.guard_skips++;continue;}
        report.guard_passes++;ok(4n*actual<=total,"guard implication");
        let residue=-1,largest=0n;for(const [v,w] of masses)if(v!==hr&&w>largest){residue=v;largest=w;}
        ok(residue>=0&&4n*BigInt(T)*BigInt(q-1)*largest>=3n*BigInt(J)*total,"nonprotected atom");
        ok(4n*BigInt(T)*qb*(total-largest)<=BigInt(q-1)*(4n*BigInt(T)*BigInt(q-1)-BigInt(J))*total/BigInt(q-1),"normalized contraction");
        surv=surv.filter(a=>Number(a.z%qb)!==residue);M*=qb;phi*=qb-1n;report.contraction_checks++;
      }
      let d=0;while(used.has(d)||BigInt(d)===h%BigInt(R))d++;
      ok(d<R&&!used.has(d)&&BigInt(d)!==h%BigInt(R),"tail assignment");used.add(d);report.tail_allocations++;
      for(const a of inventory){if(a.z===h)ok((BigInt(d)-a.z)%BigInt(R)!==0n,"protected tail");report.tail_avoidance_checks++;}
    }
  }
  return report;
}
console.log(JSON.stringify(verify(),null,2));
