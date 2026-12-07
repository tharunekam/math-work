function checkOneSidedCapacity() {
 let cases=0,squares=0,paths=0,largeContaining=0,strictCases=0,largeSquareCases=0;
 const sum=a=>a.reduce((s,v)=>s+v,0n);
 for(const [n,m] of [[2,3],[2,4],[3,3],[3,4]]){
  for(let mask=0;mask<2**(n*m);mask++)for(let trial=0;trial<5;trial++){
   const N=n+m,t=BigInt([3,4,5,6,8][trial]),p=Array.from({length:N},(_,i)=>BigInt(1+(i*i+7*i+trial*(3*i+2)+mask)%5));
   const edge=(i,j)=>i<n&&j>=n?!!(mask&(1<<(i*m+j-n))):j<n&&i>=n?!edge(j,i):false;
   const opp=i=>sum(p.filter((_,j)=>(i<n)!==(j<n)));
   const U=p.map((_,i)=>sum(p.map((pj,j)=>edge(i,j)?pj:0n)));
   if(U.slice(0,n).some(u=>u>t)||!U.slice(n).some(u=>u>t))continue;
   const large=opp(0)>2n*t;if(large)largeContaining++;
   const r=U.map(x=>x<t?t-x:0n);
   const I=p.map((_,i)=>sum(p.map((pj,j)=>edge(j,i)?pj*r[j]:0n)));
   const ZA=sum(p.slice(0,n).map((x,i)=>x*r[i])),ZB=sum(p.slice(n).map((x,j)=>x*r[n+j]));
   const C=sum(p.map((x,i)=>x*r[i]**3n)),J=sum(p.map((x,i)=>x*r[i]*(6n*I[i]-3n*r[i]**2n)));
   if(J!==6n*ZA*ZB-3n*C)throw Error("Residual-weighted marginal identity failed");
   const selected=new Map();let Q=0n;
   for(let i=0;i<n;i++)for(let k=i+1;k<n;k++)for(let j=n;j<N;j++)for(let l=j+1;l<N;l++){
    const cycle=edge(i,j)&&edge(j,k)&&edge(k,l)&&edge(l,i)?[i,j,k,l]:edge(i,l)&&edge(l,k)&&edge(k,j)&&edge(j,i)?[i,l,k,j]:null;
    if(cycle===null)continue;
    squares++;Q+=p[i]*p[j]*p[k]*p[l];const c=(mask+i+j+2*k+trial*l)%4;
    const path=[cycle[c],cycle[(c+1)%4],cycle[(c+2)%4]];selected.set(path.join(","),path);
   }
   let M=0n,sourceResidual=0n,allResidual=0n,cap=0n,intercept=0n,direct=0n;
   for(const [i,j,k] of selected.values()){
    if(!edge(i,j)||!edge(j,k))throw Error("Selected face is not a path");
    const w=p[i]*p[j]*p[k];M+=w;paths++;sourceResidual+=w*r[i];allResidual+=w*(r[i]+r[j]+r[k]);
    const complete=sum(p.map((weight,l)=>edge(k,l)&&edge(l,i)?weight:0n));
    const bound=i<n?t:opp(i)-t+r[i];
    if(complete>bound)throw Error("Hybrid completion cap failed");
    cap+=w*complete;direct+=w*(i<n?t:opp(i)-t+r[i]);intercept+=w*(i<n?t:opp(i)-t);
   }
   if(!(Q<=cap&&cap<=direct&&direct<=intercept+sourceResidual&&sourceResidual<=allResidual))throw Error("Cover inequality failed");
   if(Q<direct)strictCases++;if(large&&Q>0n)largeSquareCases++;
   cases++;
  }
 }
 return {status:"EXACT_INTEGER_DIAGNOSTIC",cases,directed_square_occurrences:squares,selected_path_occurrences:paths,cases_with_B_above_2t:largeContaining,positive_square_large_B_cases:largeSquareCases,strict_hybrid_capacity:strictCases,marginal_identity:"checked unconditionally with scaled stationary surrogate 6I-3r^2",scale_values:[3,4,5,6,8]};
}

console.log(JSON.stringify(checkOneSidedCapacity(),null,2));
