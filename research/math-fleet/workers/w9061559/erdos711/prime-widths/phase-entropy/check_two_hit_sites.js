function audit(){
 const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
 const pow=(a,b)=>BigInt(a)**BigInt(b);
 const choose=(n,r)=>{if(r<0||r>n)return 0n;let z=1n;for(let i=1;i<=r;i++)z=z*BigInt(n-i+1)/BigInt(i);return z};
 const fac=n=>{let z=1n;for(let i=2;i<=n;i++)z*=BigInt(i);return z};
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 let seed=711;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const fnum=(R,k,a)=>BigInt(R*a)*pow(k,k-1)+2n*pow(k-a,k)+BigInt(a*k)*pow(k-a,k-1);
 const out={synthetic_families:0,exact_expectations:0,sample_masks:0,nontrivial_certificates:0,constructed_certificates:0,integer_group_families:0,integer_deficient_families:0,pair_intersection_checks:0,group_floor_checks:0,site_sets:0,residue_pair_capacity_checks:0,exact_probability_checks:0,strict_probability_bounds:0,phase_vectors:0,union_bound_checks:0,failures:0};
 for(let z=0;z<80;z++){
  const R=1+rnd(4),g=5+rnd(14),s=Math.min(12,R*g-1),k=2+rnd(s-1);
  const rows=Array.from({length:g},()=>{let a=Array.from({length:s},(_,i)=>i);for(let i=s-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k)});
  const den=pow(k,k),pop=Array.from({length:1<<s},(_,i)=>i.toString(2).replace(/0/g,"").length);
  const masks=rows.map(row=>row.reduce((b,i)=>b|(1<<i),0));
  const costs=pop.map((v,m)=>v+masks.reduce((v,b)=>v+Math.max(0,2-pop[m&b]),0));
  out.synthetic_families++;
  for(let a=0;a<=k;a++){
   let total=0n,weight=0n,min=Infinity,mask=0;
   const weights=Array.from({length:s+1},(_,j)=>pow(a,j)*pow(k-a,s-j));
   for(let i=0;i<costs.length;i++){
    const w=weights[pop[i]];weight+=w;total+=BigInt(costs[i])*w;
    if(w>0n&&costs[i]<min){min=costs[i];mask=i}
    out.sample_masks++
   }
   const expectedNum=BigInt(s*a)*pow(k,k-1)+BigInt(g)*(2n*pow(k-a,k)+BigInt(a*k)*pow(k-a,k-1));
   const bound=fnum(R,k,a)*BigInt(g);
   assert(weight===pow(k,s),"normalization");
   assert(total*den===expectedNum*weight,"expectation identity");
   assert(expectedNum<=bound&&BigInt(min)*den<=bound,"expected size");
   let T=new Set(Array.from({length:s},(_,i)=>i).filter(i=>mask&(1<<i)));
   for(const row of rows){let have=row.filter(x=>T.has(x)).length;for(const x of row){if(have>=2)break;if(!T.has(x)){T.add(x);have++}}}
   assert(rows.every(row=>row.filter(x=>T.has(x)).length>=2)&&BigInt(T.size)*den<=bound,"certificate construction");
   if(bound<BigInt(g)*den)out.nontrivial_certificates++;
   out.constructed_certificates++;out.exact_expectations++;
  }
 }
 function groupCheck(rows,R,k,P,W){
  const groups=[...new Set(rows.map(r=>r.p))],g=groups.length,s=new Set(rows.flatMap(r=>r.sites)).size,m=rows.length;
  assert(groups.every(p=>rows.filter(r=>r.p===p).length<=R),"group multiplicity");
  for(const p of groups){assert(p>P&&p<=2*P&&prime(p),"prime");const group=rows.filter(r=>r.p===p);assert(group.every(r=>r.sites.length===k&&new Set(r.sites).size===k&&r.sites.every(x=>x>=0&&x<W&&x%p===group[0].sites[0]%p)),"phase")}
  let representatives=groups.map(p=>rows.find(r=>r.p===p).sites);
  for(let i=0;i<g;i++)for(let j=i+1;j<g;j++){assert(representatives[i].filter(x=>representatives[j].includes(x)).length<=1,"pair intersection");out.pair_intersection_checks++}
  if(s<m){assert(R*g*(k+g-1)>g*k*k,"strict Cauchy");assert(g>=Math.max(1,Math.floor(k*k/R-k+1)+1),"group floor");out.integer_deficient_families++;out.group_floor_checks++}
  out.integer_group_families++;
 }
 const A=[6,10,18,42,56,151,155,157,183,197];
 let rows=[];for(let p=101;p<=200;p++)if(prime(p)){let pair;for(const x of A)if(A.includes(x+p)){pair=[x,x+p];break}if(pair)rows.push({p,sites:pair})}
 assert(rows.length===11&&new Set(rows.flatMap(r=>r.sites)).size<rows.length,"positive deficient control");
 for(let shift of [0,1,7,33,101])groupCheck(rows.map(r=>({p:r.p,sites:r.sites.map(x=>x+shift)})),1,2,100,400);
 for(let z=0;z<240;z++){
  const P=[17,23,31,47,71,101][z%6],R=1+rnd(4),k=2+rnd(5),W=Math.min(P*P,2*P*R*k);
  let rows=[];for(let p=P+1;p<=2*P;p++)if(prime(p)){
   const c=rnd(p), sites=Array.from({length:Math.floor((W-1-c)/p)+1},(_,i)=>c+i*p);
   if(sites.length<k)continue;
   for(let j=0;j<R;j++){const i=rnd(sites.length-k+1);rows.push({p,sites:sites.slice(i,i+k)})}
  }
  groupCheck(rows,R,k,P,W)
 }
 function siteCheck(T,P,primes){
  let cs=primes.map(p=>{let counts=new Map();for(const x of T)counts.set(x%p,(counts.get(x%p)||0)+1);return [...counts.values()].filter(v=>v>=2).length});
  const cap=choose(T.length,2),sum=cs.reduce((a,b)=>a+b,0);assert(BigInt(sum)<=cap,"two-hit capacity");
  out.residue_pair_capacity_checks++;
  let d=[1n],den=1n;
  for(let i=0;i<primes.length;i++){let next=Array(d.length+1).fill(0n),c=BigInt(cs[i]),p=BigInt(primes[i]);for(let j=0;j<d.length;j++){next[j]+=d[j]*(p-c);next[j+1]+=d[j]*c}d=next;den*=p}
  assert(d.reduce((a,b)=>a+b,0n)===den,"phase normalization");
  for(let g=1;g<=primes.length;g++){let tail=d.slice(g).reduce((a,b)=>a+b,0n),left=tail*pow(P,g)*fac(g),right=den*cap**BigInt(g);assert(left<=right,"probability inequality");if(left>0n&&right<den*pow(P,g)*fac(g))out.strict_probability_bounds++;out.exact_probability_checks++}
  out.site_sets++;return cs;
 }
 for(let P=2;P<=4;P++){
  const W=Math.min(P*P,12),primes=Array.from({length:P},(_,i)=>P+i+1).filter(prime);
  let sets=[];for(let m=0;m<1<<W;m++){let T=Array.from({length:W},(_,i)=>i).filter(i=>m&(1<<i));siteCheck(T,P,primes);sets.push(T)}
  const den=primes.reduce((a,p)=>a*p,1),hits=Array.from({length:W+1},()=>Array(primes.length+1).fill(0));
  for(let v=0;v<den;v++){
   let u=v,phase=primes.map(p=>{let c=u%p;u=Math.floor(u/p);return c});out.phase_vectors++;
   let mx=Array(W+1).fill(0);
   for(const T of sets){let good=primes.filter((p,i)=>T.filter(x=>x%p===phase[i]).length>=2).length;mx[T.length]=Math.max(mx[T.length],good)}
   for(let t=0;t<=W;t++)for(let g=1;g<=primes.length;g++)if(mx[t]>=g)hits[t][g]++;
  }
  for(let t=0;t<=W;t++)for(let g=1;g<=primes.length;g++){assert(BigInt(hits[t][g])*pow(P,g)*fac(g)<=BigInt(den)*choose(W,t)*choose(t,2)**BigInt(g),"global T union bound");out.union_bound_checks++}
 }
 for(let z=0;z<1200;z++){
  const P=[11,17,29,47,71,101][z%6],W=Math.min(P*P,6*P),primes=Array.from({length:P},(_,i)=>P+i+1).filter(prime);
  let t=2+rnd(25),T=new Set();while(T.size<t)T.add(rnd(W));
  siteCheck([...T],P,primes)
 }
 return out;
}
console.log(JSON.stringify(audit()));
