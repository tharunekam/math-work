function audit(){
 const out={families:0,strictDeficient:0,nontrivialCertificates:0,conditionalSteps:0,degreeInequalities:0,exhaustiveSamples:0,expectationIdentities:0,certificateRows:0,phaseAssignments:0,phaseHallSubsets:0,phaseDeficiencies:0,capacityChecks:0,probabilityBounds:0,primePairChecks:0,failures:0};
 function check(x){if(!x)throw Error("audit assertion failed")}
 let seed=7110901; function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 const pow=(a,b)=>BigInt(a)**BigInt(b);
 function choose(n,k){let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z}
 function union(rows,ix){return new Set(ix.flatMap(i=>rows[i]))}
 function certificate(rows,q,brute){
  const m=rows.length,k=rows[0].length,A=union(rows,rows.map((_,i)=>i)),s=A.size;
  check(s<m);out.strictDeficient++;out.families++;
  let degree=new Map([...A].map(x=>[x,rows.filter(r=>r.includes(x)).length]));
  for(const h of degree.values()){check(BigInt(h)*pow(q-1,h)<=BigInt(q-1)*pow(q,h));out.degreeInequalities++}
  const state=Array(m).fill(-1);
  function numerator(){
   const r=state.filter(x=>x===-1).length,e=state.filter(x=>x===1).length;
   let v=BigInt(k*e)*pow(q,r)+(r?BigInt(k*r)*pow(q,r-1):0n);
   for(const [x,h] of degree){let rem=0,hit=false;
    for(let i=0;i<m;i++)if(rows[i].includes(x)){if(state[i]===1){hit=true;break}if(state[i]===-1)rem++}
    if(!hit)v+=2n*BigInt(h)*pow(q-1,rem)*pow(q,r-rem)
   }
   return v
  }
  const init=numerator();
  check(init<=BigInt(k*m)*pow(q,m-1)+2n*BigInt(s*(q-1))*pow(q,m));out.expectationIdentities++;
  if(brute){
   let agg=0n;
   for(let mask=0;mask<(1<<m);mask++){
    let ix=rows.map((_,i)=>i).filter(i=>mask>>i&1),u=union(rows,ix);
    let z=rows.reduce((acc,r)=>acc+r.filter(x=>!u.has(x)).length,0);
    agg+=BigInt(k*ix.length+2*z)*pow(q-1,m-ix.length);out.exhaustiveSamples++
   }
   check(agg===init);out.expectationIdentities++
  }
  for(let i=0;i<m;i++){
   let prev=numerator();state[i]=0;let no=numerator();state[i]=1;let yes=numerator();
   check(BigInt(q-1)*no+yes===prev);out.conditionalSteps++;
   state[i]=yes<=no?1:0
  }
  let ix=rows.map((_,i)=>i).filter(i=>state[i]===1),u=union(rows,ix);
  let f=rows.filter((r,i)=>state[i]!==1&&r.filter(x=>u.has(x)).length<Math.ceil(k/2)).length;
  check(BigInt(ix.length+f)*BigInt(q*k)<=BigInt(m)*BigInt(k+2*q*(q-1)));
  check(u.size<=m-1);out.certificateRows+=m;
  if(k+2*q*(q-1)<q*k)out.nontrivialCertificates++;
 }
 for(let j=0;j<80;j++){
  let m=4+rng(7),s=m-1-rng(Math.floor(m/2)),k=1+rng(s),q=2+rng(4);
  let rows=Array.from({length:m},()=>{let a=new Set();while(a.size<k)a.add(rng(s));return [...a]});
  certificate(rows,q,true)
 }
 for(let j=0;j<28;j++){
  let m=32+rng(80),s=m-1-rng(Math.floor(m/4)),k=8+rng(s-7),q=Math.ceil(Math.sqrt(k));
  let rows=Array.from({length:m},()=>{let a=new Set();while(a.size<k)a.add(rng(s));return [...a]});
  certificate(rows,q,false)
 }
 // Capacity of residue labels for fixed seed support: exact enumeration.
 for(let j=0;j<500;j++){
  let p=2+rng(100),s=1+rng(90),k=1+rng(70),u=new Set();
  while(u.size<s)u.add(rng(10000)-5000);
  let counts=Array(p).fill(0);for(let x of u)counts[(x%p+p)%p]++;
  check(counts.filter(x=>x>=Math.ceil(k/2)).length<=Math.floor(s/Math.ceil(k/2)));out.capacityChecks++
 }
 // Enumerate independent phase models, including a positive deficient prime witness.
 const witness=new Map([[2,[0,2]],[3,[2,5]],[5,[0,5]],[7,[0,7]],[11,[2,13]],[13,[0,13]]]);
 const models=[{ps:[2,3,5,7,11,13],k:2,q:2,w:true}];
 for(let j=0;j<16;j++)models.push({ps:[2,3,5,7],k:1+rng(4),q:2,w:false});
 for(const {ps,k,q,w} of models){
  const N=ps.length,P=Math.min(...ps),total=ps.reduce((a,b)=>a*b,1),counts=Array(N+1).fill(0);
  const rows=ps.map(p=>Array.from({length:p},(_,a)=>{
   if(w&&witness.get(p)[0]%p===a)return witness.get(p);
   let start=a+p*(rng(7)-3);return Array.from({length:k},(_,i)=>start+i*p)
  }));
  for(let c=0;c<total;c++){
   let h=c,R=ps.map((p,i)=>{let r=rows[i][h%p];h=Math.floor(h/p);return r}),bad=Array(N+1).fill(false);
   for(let mask=1;mask<(1<<N);mask++){
    let ix=R.map((_,i)=>i).filter(i=>mask>>i&1),u=union(R,ix);out.phaseHallSubsets++;
    if(u.size<ix.length){bad[ix.length]=true;out.phaseDeficiencies++}
   }
   for(let m=1;m<=N;m++)if(bad[m])counts[m]++;
   if(k-1<P)for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){check(R[i].filter(x=>R[j].includes(x)).length<=1);out.primePairChecks++}
   out.phaseAssignments++
  }
  for(let m=1;m<=N;m++){
   let a=Math.min(P,Math.floor((m-1)/Math.ceil(k/2))),e=Math.min(m,Math.floor(m*(k+2*q*(q-1))/(q*k)));
   let bound=0n;for(let j=0;j<=e;j++)bound+=choose(m,j)*pow(2,j)*pow(a,m-j)*pow(P,j);
   check(BigInt(counts[m])*pow(P,m)<=BigInt(total)*choose(N,m)*bound);out.probabilityBounds++
  }
  if(w)check(counts[N]>0)
 }
 check(out.nontrivialCertificates>0&&out.phaseDeficiencies>0);
 return out
}
console.log(JSON.stringify(audit(),null,2));
