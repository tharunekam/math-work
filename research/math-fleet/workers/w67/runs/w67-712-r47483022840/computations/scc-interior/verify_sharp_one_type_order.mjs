function sharpOrderDiagnostic() {
 const sum=a=>a.reduce((s,v)=>s+v,0n),min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 let profiles=0,rows=0,orderedPrefixes=0,inversionIdentities=0,coefficientTests=0,fullThresholdCases=0,partialIntervals=0;
 for(const [n,m]of [[2,2],[2,3],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let trial=0;trial<4;trial++){
  const N=n+m,t=BigInt([4,7,11,18][trial]),p=Array.from({length:N},(_,i)=>BigInt(1+(3*mask+i*i+trial*(i+3))%6));
  const edge=(i,j)=>i<n&&j>=n?Boolean(mask&(1<<(m*i+j-n))):j<n&&i>=n?!edge(j,i):false;
  const U=p.map((_,i)=>sum(p.map((w,j)=>edge(i,j)?w:0n))),res=U.map(u=>max(0n,t-u)),D=sum(p.map((w,i)=>w*res[i]**2n)),L=sum(p);
  for(const side of [false,true]){
   const ai=Array.from({length:side?n:m},(_,i)=>i+(side?0:n)),bi=Array.from({length:side?m:n},(_,i)=>i+(side?n:0)).sort((i,j)=>Number(U[i]-U[j])||i-j);
   const A=sum(ai.map(i=>p[i])),B=sum(bi.map(i=>p[i])),S=min(t,B);let C=0n;
   const choices=[[0n,1n],[1n,1n],[2n,1n],[23n,10n],[3n,1n],[6n,1n]];
   for(const a of ai){
    let pos=0n,s=0n,inside=0n,g=0n,linear=0n,inv=0n,seen=0n;
    for(const b of bi){
     const w=min(p[b],max(0n,S-pos)),flag=edge(b,a);
     if(w>0n&&w<p[b])partialIntervals++;
     if(flag){s+=w;g+=w*(2n*t-2n*pos-w);linear+=w*(2n*S-2n*pos-w);seen+=p[b];}
     else{inside+=s*w;inv+=seen*p[b];}
     pos+=w;
    }
    if(s*s+2n*inside!==linear)throw Error("Prefix inversion moment failed");inversionIdentities++;
    for(const [k,d]of choices){
     if(2n*(3n*d*res[a]**2n+k*inv)<6n*d*(t-S)**2n+k*g)throw Error("One-row sharp prefix inequality failed");
     rows++;
    }
    C+=p[a]*inv;
   }
   for(const [k,d]of choices){
    if(A>=t||B>=t){if(36n*d*(3n*d*D+k*C)<(18n*k*d-k*k)*t**3n)throw Error("Universal sharp coefficient lower bound failed");fullThresholdCases++;}
    if(k*10n>=23n*d&&d*(t**3n-max(0n,t-L)**3n)>3n*d*D+k*C)throw Error("Rational universal threshold failed");
    coefficientTests++;
   }
   orderedPrefixes++;
  }profiles++;
 }
 const N=15,t=90n,p=Array.from({length:30},(_,i)=>i<N?BigInt(59+2*i):6n),edge=(i,j)=>i<N&&j>=N?i!==j-N:i>=N&&j<N?i-N===j:false;
 const U=p.map((_,i)=>sum(p.map((w,j)=>edge(i,j)?w:0n))),D=sum(p.map((w,i)=>w*max(0n,t-U[i])**2n));
 const mark=new Set();let M=0n,squares=0,quads=0;
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){mark.add([N+i,i,N+j].join(","));M+=p[N+i]*p[i]*p[N+j];}
 for(let a=0;a<N;a++)for(let c=a+1;c<N;c++)for(let b=N;b<2*N;b++)for(let d=b+1;d<2*N;d++){
  quads++;const cy=edge(a,b)&&edge(b,c)&&edge(c,d)&&edge(d,a)?[a,b,c,d]:edge(a,d)&&edge(d,c)&&edge(c,b)&&edge(b,a)?[a,d,c,b]:null;
  if(!cy)continue;squares++;if(!cy.some((_,i)=>mark.has([cy[i],cy[(i+1)%4],cy[(i+2)%4]].join(","))))throw Error("Counterexample square missed");
 }
 if((3n*D+2n*M)*8100n!==8089n*t**3n||sum(p)<=t)throw Error("Counterexample fraction failed");
 return {status:"EXACT_ORDERED_PREFIX_AND_SHARPNESS_DIAGNOSTIC",weighted_profiles:profiles,ordered_prefixes:orderedPrefixes,
  inversion_moment_identities:inversionIdentities,single_row_coefficient_tests:rows,directional_coefficient_tests:coefficientTests,
  above_one_part_threshold_tests:fullThresholdCases,split_vertex_occurrences_across_row_controls:partialIntervals,
  K2_counterexample:{parts:[15,15],integer_threshold:String(t),A_weights:p.slice(0,N).map(Number),B_weights:p.slice(N).map(Number),
   weighted_variance_sum:String(D),weighted_missing_mass:String(M),selected_ABB_faces:mark.size,checked_two_by_two_subsets:quads,
   actual_directed_squares:squares,cubic_objective:String(3n*D+2n*M),cubic_target:String(t**3n),normalized_fraction:"8089/8100"}};
}

console.log(JSON.stringify(sharpOrderDiagnostic(),null,2));
