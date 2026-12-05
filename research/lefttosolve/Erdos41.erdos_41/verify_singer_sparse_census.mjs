// Enumerate every normalized degree-four projective chart, retaining all
// unit multipliers whose sorted second term could be at most 8.
// The dense reference method is replayed only for small characteristics.
function singerSparseDeadline(q, minSeed=7,stopRank=21) {
  const q2=q*q,q3=q2*q,q4=q3*q,v=(q4-1)/(q-1);
  const mod=x=>(x%q+q)%q;
  function step(z,coeff) {
    const a=z%q,b=Math.floor(z/q)%q,c=Math.floor(z/q2)%q,d=Math.floor(z/q3);
    return mod(-d*coeff[0])+q*mod(a-d*coeff[1])+q2*mod(b-d*coeff[2])+q3*mod(c-d*coeff[3]);
  }
  let polynomial=null;
  for(let a3=0;a3<q&&!polynomial;a3++)for(let a2=0;a2<q&&!polynomial;a2++)
    for(let a1=0;a1<q&&!polynomial;a1++)for(let a0=1;a0<q&&!polynomial;a0++){
      const C=[a0,a1,a2,a3];let z=1,n=0;
      do{z=step(z,C);n++}while(z!==1&&n<q4);
      if(z===1&&n===q4-1)polynomial=C;
    }
  if(!polynomial)throw new Error("primitive quartic not found");
  const log=new Int32Array(q4);log.fill(-1);
  let point=1;
  for(let i=0;i<q4-1;i++){if(log[point]!==-1||point===0)throw Error("primitive cycle failure");log[point]=i;point=step(point,polynomial);}
  if(point!==1)throw new Error("cycle did not close");
  const gcd=(a,b)=>b===0?a:gcd(b,a%b);
  const inverse=(a,m)=>{let r=a,t=m,x=1,y=0;while(t){const k=Math.floor(r/t);[r,t]=[t,r-k*t];[x,y]=[y,x-k*y]}if(r!==1)throw Error("nonunit");return (x%m+m)%m;};
  let unitCount=0;for(let u=1;u<v;u++)if(gcd(u,v)===1)unitCount++;
  const seeds=new Map(),hist=Array(Math.min(stopRank,q+1)+1).fill(0);
  let lines=0,changes=0,eligible=0;
  for(let c1=0;c1<q;c1++)for(let c2=0;c2<q;c2++)for(let c3=0;c3<q;c3++){
    if((c1||c2||c3)!==1)continue;
    const z=c1*q+c2*q2+c3*q3;
    if(log[z]%(q2+1)===0)continue;
    const column=[0];for(let a=0;a<q;a++)column.push(log[z+a]%v);
    if(new Set(column).size!==q+1)throw new Error("duplicate point");
    lines++;
    const units=new Set();
    for(const r of column) {
      if(r===0)continue;
      const g=gcd(r,v),m=v/g;
      if(g>8)continue;
      const h=inverse(r/g,m);
      for(let d=g;d<=8;d+=g) {
        const first=((d/g)*h)%m;
        for(let k=0;k<g;k++){const u=first+k*m;if(gcd(u,v)===1)units.add(u);}
      }
    }
    changes+=unitCount;eligible+=units.size;hist[1]+=unitCount-units.size;
    for(const u of units){
      const r=column.map(x=>(x*u)%v).sort((a,b)=>a-b);
      let k=0;
      while(k<Math.min(stopRank,r.length) && r[k]<=(k+1)**3)k++;
      hist[k]++;
      if(k>=minSeed){
        const prefix=r.slice(0,k);
        const key=prefix.join(",");
        if(!seeds.has(key))seeds.set(key,{row:prefix,z:[c1,c2,c3],u});
      }
    }
  }
  return {q,modulus:v,poly:polynomial,lines,units:unitCount,presentations:changes,two_rank_candidates:eligible,prefix_histogram:hist,seed_count:seeds.size,records:[...seeds.values()]};
}

function singerDeadline(q, minSeed=10) {
  const q2=q*q,q3=q2*q,q4=q3*q,v=(q4-1)/(q-1);
  const mod=x=>(x%q+q)%q;
  function step(z,coeff) {
    const a=z%q,b=Math.floor(z/q)%q,c=Math.floor(z/q2)%q,d=Math.floor(z/q3);
    return mod(-d*coeff[0])+q*mod(a-d*coeff[1])+q2*mod(b-d*coeff[2])+q3*mod(c-d*coeff[3]);
  }
  let polynomial=null;
  for(let a3=0;a3<q&&!polynomial;a3++)for(let a2=0;a2<q&&!polynomial;a2++)
    for(let a1=0;a1<q&&!polynomial;a1++)for(let a0=1;a0<q&&!polynomial;a0++){
      const C=[a0,a1,a2,a3];let z=1,n=0;
      do{z=step(z,C);n++}while(z!==1&&n<q4);
      if(z===1&&n===q4-1)polynomial=C;
    }
  if(!polynomial)throw new Error("primitive quartic not found");
  const log=new Int32Array(q4);log.fill(-1);
  let point=1;
  for(let i=0;i<q4-1;i++){if(log[point]!==-1||point===0)throw Error("primitive cycle failure");log[point]=i;point=step(point,polynomial);}
  if(point!==1)throw new Error("cycle did not close");
  const gcd=(a,b)=>b===0?a:gcd(b,a%b);
  const units=[];for(let u=1;u<v;u++)if(gcd(u,v)===1)units.push(u);
  const seeds=new Map(),hist=Array(Math.min(20,q+1)+1).fill(0);
  let lines=0,changes=0;
  for(let c1=0;c1<q;c1++)for(let c2=0;c2<q;c2++)for(let c3=0;c3<q;c3++){
    if((c1||c2||c3)!==1)continue;
    const z=c1*q+c2*q2+c3*q3;
    if(log[z]%(q2+1)===0)continue;
    const column=[0];for(let a=0;a<q;a++)column.push(log[z+a]%v);
    if(new Set(column).size!==q+1)throw new Error("duplicate point");
    lines++;
    for(const u of units){
      changes++;
      const r=column.map(x=>(x*u)%v).sort((a,b)=>a-b);
      let k=0;
      while(k<Math.min(20,r.length) && r[k]<=(k+1)**3)k++;
      hist[k]++;
      if(k>=minSeed){
        const prefix=r.slice(0,k);
        const key=prefix.join(",");
        if(!seeds.has(key))seeds.set(key,{row:prefix,z:[c1,c2,c3],u});
      }
    }
  }
  return {q,modulus:v,poly:polynomial,lines,units:units.length,presentations:changes,prefix_histogram:hist,seed_count:seeds.size,records:[...seeds.values()]};
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73];
const census=[];
for(const q of primes){
  const a=singerSparseDeadline(q,5);
  if(q<=29){
    const b=singerDeadline(q,5);
    const support=x=>[...x.records.map(r=>r.row.join(','))].sort().join(';');
    if(a.prefix_histogram.some((count,i)=>count!==(b.prefix_histogram[i]??0))||support(a)!==support(b))throw Error('dense mismatch at '+q);
  }
  census.push({q,period:a.modulus,irreducible_primitive_quartic:a.poly,lines:a.lines,unit_multipliers:a.units,presentations:a.presentations,
    multipliers_passing_second_rank:a.two_rank_candidates,histogram:a.prefix_histogram,
    distinct_prefixes_length_ge_five:a.seed_count,examples:a.records});
}
console.log(JSON.stringify(census,null,2));