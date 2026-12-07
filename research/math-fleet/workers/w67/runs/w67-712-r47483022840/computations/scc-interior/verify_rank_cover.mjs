function verifyRankCover() {
 const sum=x=>x.reduce((s,y)=>s+y,0n),min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
 let profiles=0,rows=0,squares=0,positiveRankDeficits=0,oneTypeTests=0,sharpSingle=0;
 for(const [n,m] of [[2,2],[2,3],[3,3],[3,4]]){
  for(let mask=0;mask<2**(n*m);mask++)for(let tr=0;tr<4;tr++){
   const N=n+m,t=BigInt(tr+3);
   const p=Array.from({length:N},(_,i)=>BigInt(2+(mask+6*i*i+tr*(i+2))%5));
   const B=sum(p.slice(n));if(B<t)continue;
   const edge=(i,j)=>i<n&&j>=n?Boolean(mask&(1<<(m*i+j-n))):j<n&&i>=n?!edge(j,i):false;
   const U=p.map((_,i)=>sum(p.map((w,j)=>edge(i,j)?w:0n))),r=U.map(x=>max(0n,t-x));
   const I=p.map((_,i)=>sum(p.map((w,j)=>edge(j,i)?w*r[j]:0n))),cover=new Map();
   for(let i=0;i<n;i++)for(let k=i+1;k<n;k++)for(let j=n;j<N;j++)for(let l=j+1;l<N;l++){
    const c=edge(i,j)&&edge(j,k)&&edge(k,l)&&edge(l,i)?[i,j,k,l]:edge(i,l)&&edge(l,k)&&edge(k,j)&&edge(j,i)?[i,l,k,j]:null;if(!c)continue;
    squares++;const pick=tr===0?1+2*((mask+i+j)%2):(mask+i+2*j+k+3*l+tr)%4;
    const f=[c[pick],c[(pick+1)%4],c[(pick+2)%4]];cover.set(f.join(","),f);
   }
   const allFace=[...cover.values()],M=sum(allFace.filter(([s])=>s<n).map(([i,j,k])=>p[i]*p[j]*p[k]));
   let total=0n;
   for(let b=n;b<N;b++){
    const mB=sum(allFace.filter(f=>f.includes(b)).map(f=>f.filter(i=>i!==b).map(i=>p[i]).reduce((x,y)=>x*y,1n)));
    let positive=0n,rect=0n,minTotal=0n,delta=0n;
    for(let j=n;j<N;j++)if(j!==b){let x=0n,y=0n,hx=0n,hy=0n;
     for(let a=0;a<n;a++){
      if(edge(j,a)&&edge(a,b)){x+=p[a];if(cover.has([j,a,b].join(",")))hx+=p[a];}
      if(edge(b,a)&&edge(a,j)){y+=p[a];if(cover.has([b,a,j].join(",")))hy+=p[a];}
     }
     const g=max(0n,min(x,y)-hx-hy),R=(x-hx)*(y-hy);
     if(g*g>R||x-y!==U[j]-U[b])throw Error("Pair deficit identity");
     positive+=p[j]*g;rect+=p[j]*R;minTotal+=p[j]*min(x,y);delta+=p[j]*max(0n,U[j]-U[b]);
    }
    const incoming=sum(p.slice(0,n).map((w,a)=>edge(a,b)?w*(B-U[a]):0n));
    if(minTotal!==incoming-delta||t*incoming<B*I[b]||positive*positive>(B-p[b])*rect)throw Error("Rank incidence or Cauchy");
    const D=max(0n,incoming-delta-mB);if(D>positive||p[b]*rect>B*M)throw Error("Single-row charge");
    if(D>0n)positiveRankDeficits++;if(p[b]*rect===B*M&&M>0n)sharpSingle++;
    if(M===0n&&delta===0n){if(mB<incoming)throw Error("One-type maximum");oneTypeTests++;}
    total+=p[b]*rect;rows++;
   }
   if(total>2n*B*M)throw Error("Sum of rank charges");profiles++;
  }
 }
 return {status:"EXACT_RANK_COVER_INTEGER_DIAGNOSTIC",profiles,rows,square_occurrences:squares,positive_unweighted_rank_deficits:positiveRankDeficits,maximum_rows_in_single_type_covers:oneTypeTests,positive_equality_in_loose_full_capacity:sharpSingle};
}

console.log(JSON.stringify(verifyRankCover(),null,2));
