function audit(){
 let seed=824977;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const xor=(a,b)=>a.map((x,i)=>x^b[i]);
 const rank=(rows,n)=>{let a=rows.slice(),r=0;for(let j=0;j<n;j++){let i=r;while(i<a.length&&!((a[i]>>j)&1))i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];for(let k=r+1;k<a.length;k++)if((a[k]>>j)&1)a[k]^=a[r];r++}return r};
 const rad=(a,n)=>{let basis=[];for(let x=1;x<(1<<n);x++)if(a.every(y=>!parity(y&x))&&rank([...basis,x],n)>basis.length)basis.push(x);return basis};
 const restrict=(a,bs)=>bs.map(x=>{let y=0;for(let i=0;i<a.length;i++)if((x>>i)&1)y^=a[i];let row=0;for(let j=0;j<bs.length;j++)row|=parity(y&bs[j])<<j;return row});
 const alt=n=>{let a=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd(17)<8){a[i]^=1<<j;a[j]^=1<<i}return a};
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 let counts={instances:0,adaptiveSteps:0,createdLowRankSteps:0,scalarRankChecks:0,weightedPairChecks:0,partitionIdentityChecks:0,jensenDiagnostics:0,terminalGapChecks:0,nonemptyInitialBalls:0,differenceSpanChecks:0,nontrivialDifferenceSpans:0,nonzeroTerminalMaps:0};
 for(let it=0;it<700;it++){
  let n=3+rnd(8),h=2+rnd(6),N=1<<h,s=2+2*rnd(3),r=Math.floor(s/2);let base=Array.from({length:h},()=>alt(n)),T=it%3?alt(n):Array(n).fill(0);
  let forms=Array.from({length:N},(_,x)=>{let a=T.slice();for(let i=0;i<h;i++)if((x>>i)&1)a=xor(a,base[i]);return a});
  let d=n,paid=0,f=forms;
  let rankVec=(a,dim)=>a.map(x=>rank(x,dim));
  let scalarRanks=(a,dim)=>a.map(x=>rank(xor(a[0],x),dim));
  let original=scalarRanks(f,d),ar=rankVec(f,d),A=ar.map((v,i)=>v<=r?i:-1).filter(x=>x>=0);
  let Zinit=ar.reduce((z,v)=>z+2**(n-v),0);
  for(;;){
   let rs=scalarRanks(f,d);
   let eligible=rs.map((q,i)=>q>0&&q<=s?i:-1).filter(i=>i>=0);
   counts.scalarRankChecks+=N;
   if(!eligible.length)break;
   let fresh=eligible.filter(i=>original[i]>s);
   let l=fresh.length?fresh[rnd(fresh.length)]:eligible[rnd(eligible.length)],q=rs[l];
   if(original[l]>s)counts.createdLowRankSteps++;
   let M=xor(f[0],f[l]),bs=rad(M,d);
   check(bs.length===d-q,"radical dimension");
   let nf=f.map(x=>restrict(x,bs)),nr=rankVec(nf,bs.length),weights=ar.map(v=>2**(n-v)),Z=weights.reduce((a,b)=>a+b,0);
   let overlap=0,drop=0,Znew=0,expanded=0;
   for(let i=0;i<N;i++){
    let j=i^l,delta=ar[i]-nr[i];
    check(delta>=0&&delta+ar[j]-nr[j]>=q,"pair rank drop");
    check(Math.abs(ar[i]-ar[j])<=q,"rank Lipschitz");
    check(weights[i]<=2**q*weights[j],"Gibbs ratio");
    overlap+=Math.min(weights[i],weights[j]);drop+=weights[i]*delta;Znew+=2**(n-nr[i]);expanded+=weights[i]*2**delta;
    counts.weightedPairChecks++;
   }
   check(overlap*2**q>=Z&&2*drop>=overlap*q,"weighted rank step");
   check(Znew===expanded,"partition expansion");
   counts.partitionIdentityChecks++;
   let gain=Math.log2(Znew/Z);
   check(gain+1e-12>=drop/Z&&gain+1e-12>=q/2**(s+1),"Jensen diagnostic");
   counts.jensenDiagnostics++;
   paid+=q;d=bs.length;f=nf;ar=nr;
   check(paid<=2**(s+1)*(h+n-Math.log2(Zinit))+1e-10,"global free-energy bound");
   counts.adaptiveSteps++;
  }
  let rs=scalarRanks(f,d);
  check(rs.every(q=>q===0||q>s),"terminal rank gap");
  counts.terminalGapChecks+=N;
  if(rs.some(Boolean))counts.nonzeroTerminalMaps++;
  if(A.length){
   counts.nonemptyInitialBalls++;
   let span=new Set([0]);for(let a of A)for(let x of [...span])span.add(x^a^A[0]);
   if(span.size>1)counts.nontrivialDifferenceSpans++;
   for(let x of span){check(rs[x]===0,"whole original difference span must vanish");counts.differenceSpanChecks++}
  }
  counts.instances++;
 }
 return counts;
}
console.log(JSON.stringify(audit()));
