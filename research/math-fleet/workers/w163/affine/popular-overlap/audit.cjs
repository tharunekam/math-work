function audit(){
 let seed=19495127;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const xor=(a,b)=>a.map((x,i)=>x^b[i]);
 const rank=(rows,n)=>{let a=rows.slice(),r=0;for(let j=0;j<n;j++){let i=r;while(i<a.length&&!((a[i]>>j)&1))i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];for(let k=r+1;k<a.length;k++)if((a[k]>>j)&1)a[k]^=a[r];r++}return r};
 const rad=(a,n)=>{let basis=[];for(let x=1;x<(1<<n);x++)if(a.every(y=>!parity(y&x))&&rank([...basis,x],n)>basis.length)basis.push(x);return basis};
 const restrict=(a,bs)=>bs.map(x=>{let y=0;for(let i=0;i<a.length;i++)if((x>>i)&1)y^=a[i];let row=0;for(let j=0;j<bs.length;j++)row|=parity(y&bs[j])<<j;return row});
 const alt=n=>{let a=Array(n).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rnd(17)<8){a[i]^=1<<j;a[j]^=1<<i}return a};
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 let counts={weightedPairs:0,positiveWeightedPairs:0,compressionSteps:0,weightedFamilies:0,uniformFamilies:0,finalSpanChecks:0,packingChecks:0,nontrivialPacking:0,nonAffineSupports:0};
 for(let it=0;it<550;it++){
  let n=2+rnd(7),h=2+rnd(6),N=1<<h;let base=Array.from({length:h},()=>alt(n)),T=alt(n);
  let forms=Array.from({length:N},(_,x)=>{let a=T.slice();for(let i=0;i<h;i++)if((x>>i)&1)a=xor(a,base[i]);return a});
  let weights=Array.from({length:N},()=>it%2?rnd(7):+(rnd(13)<(it%5+3)));
  if(!weights.some(Boolean))weights[0]=1;
  let total=weights.reduce((a,b)=>a+b,0),overlap=l=>weights.reduce((s,w,a)=>s+Math.min(w,weights[a^l]),0),pop=Array.from({length:N-1},(_,i)=>i+1).filter(l=>2*overlap(l)>=total);
  let potential=(f,dim)=>f.reduce((s,a,i)=>s+weights[i]*rank(a,dim),0);
  let mu=potential(forms,n),dim=n,paid=0;
  for(let l=1;l<N;l++){
   let d=xor(forms[0],forms[l]),q=rank(d,n),bs=rad(d,n);
   check(bs.length===n-q,"radical dimension");
   let s=potential(forms.map(a=>restrict(a,bs)),bs.length),w=overlap(l);
   check(w*q<=2*(mu-s),"weighted rank drop");
   counts.weightedPairs++;if(w*q>0)counts.positiveWeightedPairs++;
  }
  let f=forms;
  for(let l of pop){
   let d=xor(f[0],f[l]),q=rank(d,dim);
   if(!q)continue;
   let bs=rad(d,dim),old=potential(f,dim);f=f.map(a=>restrict(a,bs));dim=bs.length;
   let next=potential(f,dim);
   check(total*q<=4*(old-next),"half-overlap rank drop");
   paid+=q;counts.compressionSteps++;
   check(total*paid<=4*mu,"telescoping budget");
  }
  let span=new Set([0]);for(let l of pop)for(let a of [...span])span.add(a^l);
  for(let l of span){check(rank(xor(f[0],f[l]),dim)===0,"span not annihilated");counts.finalSpanChecks++}
  counts.weightedFamilies++;
  if(it%2===0){
   counts.uniformFamilies++;
   const a=total;let support=weights.map((w,i)=>w?i:-1).filter(i=>i>=0),as=new Set(support);
   if(support.some(x=>support.some(y=>!as.has(x^y^support[0]))))counts.nonAffineSupports++;
   for(let theta=1;theta*N<a*a;theta++){
    let D=new Set([0]);for(let l=1;l<N;l++)if(overlap(l)>=theta)for(let x of [...D])D.add(x^l);
    const q=N/D.size;check(q*(a*a-N*theta)<=N*(a-theta),"packing inequality");
    counts.packingChecks++;if(q>1)counts.nontrivialPacking++;
   }
  }
 }
 return counts;
}
console.log(JSON.stringify(audit()));
