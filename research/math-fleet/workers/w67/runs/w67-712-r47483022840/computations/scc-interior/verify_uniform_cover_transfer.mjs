function verifyUniformConversion(){
 const sum=a=>a.reduce((s,v)=>s+v,0n),max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
 let profiles=0,squares=0,mixedTests=0,sharpTests=0,finiteMassTests=0;
 const cases=[];for(const[n,m]of [[2,3],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)cases.push([n,m,BigInt(mask)]);
 let state=1041329n;for(let z=0;z<400;z++){const[n,m]=[[4,13],[6,8],[7,7],[5,10],[3,19]][z%5];let b=0n;for(let j=0;j<m*n;j++){state=(1103515245n*state+12345n)&0x7fffffffn;b|=((state>>17n)&1n)<<BigInt(j);}cases.push([n,m,b]);}
 for(const[n,m,mask]of cases)for(let tr=0;tr<3;tr++){
  const alpha=BigInt([1,3,5][tr]),beta=BigInt([1,5,2][tr]),t=BigInt([3,7,11][tr]),N=n+m;
  const p=Array.from({length:N},(_,i)=>i<n?alpha:beta),edge=(i,j)=>i<n&&j>=n?!!(mask&(1n<<BigInt(i*m+j-n))):j<n&&i>=n?!edge(j,i):false;
  const u=p.map((_,i)=>sum(p.map((w,j)=>edge(i,j)?w:0n))),D=sum(p.map((w,i)=>w*max(0n,t-u[i])**2n)),L=sum(p),F=t**3n-max(0n,t-L)**3n;
  function paired(aa,bb){let C=0n;for(let l=0;l<bb.length;l++)for(let h=l+1;h<bb.length;h++){const i=bb[l],j=bb[h];let x=0n,y=0n;for(let a of aa){if(edge(i,a)&&edge(a,j))x+=p[a];if(edge(j,a)&&edge(a,i))y+=p[a];}C+=p[i]*p[j]*min(x,y);}return C;}
  const ai=Array.from({length:n},(_,i)=>i),bi=Array.from({length:m},(_,j)=>j+n),CA=paired(bi,ai),CB=paired(ai,bi),marked=new Map();
  for(let a=0;a<n;a++)for(let c=a+1;c<n;c++)for(let j=n;j<N;j++)for(let k=j+1;k<N;k++){
   const v=edge(a,j)&&edge(j,c)&&edge(c,k)&&edge(k,a)?[a,j,c,k]:edge(a,k)&&edge(k,c)&&edge(c,j)&&edge(j,a)?[a,k,c,j]:null;
   if(!v)continue;squares++;const q=(a+3*c+2*j+k+tr)%4,f=[v[q],v[(q+1)%4],v[(q+2)%4]];marked.set(f.join(","),f);
  }
  const fs=[...marked.values()],weighted=ls=>sum(ls.map(([i,j,k])=>p[i]*p[j]*p[k])),Ma=weighted(fs.filter(f=>f[0]<n)),Mb=weighted(fs.filter(f=>f[0]>=n));
  if(alpha*(CB-Mb)>BigInt(m-1)*beta*Ma||beta*(CA-Ma)>BigInt(n-1)*alpha*Mb)throw Error("Mixed face conversion failed");mixedTests+=2;
  if((n-1)*(m-1)<=36&&3n*D+8n*(Ma+Mb)<F)throw Error("Full mixed inequality failed");
  for(const [C,A,B]of [[CB,BigInt(n)*alpha,BigInt(m)*beta],[CA,BigInt(m)*beta,BigInt(n)*alpha]]){
   if(2n*A<=39n*t){if(21n*D+16n*C<7n*F)throw Error("Finite normalized mass coefficient failed");finiteMassTests++;}
   if(A>=t||B>=t){if(36n*100n*(3n*10n*D+23n*C)<(18n*23n*10n-23n*23n)*10n*t**3n)throw Error("Sharp transfer threshold failed");sharpTests++;}
  }profiles++;
 }
 return {status:"EXACT_UNIFORM_CONVERSION_CONTROLS",weighted_profiles:profiles,actual_square_occurrences:squares,cellwise_face_conversion_checks:mixedTests,finite_mass_coefficient_checks:finiteMassTests,sharp_profile_checks:sharpTests,nonexhaustive_large_sizes:[[4,13],[6,8],[7,7],[5,10],[3,19]]};
}

console.log(JSON.stringify(verifyUniformConversion(),null,2));
