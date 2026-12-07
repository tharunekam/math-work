function oneTypeBlockDiagnostic() {
 const sum=a=>a.reduce((x,y)=>x+y,0n),min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
 let profiles=0,small=0,steps=0,deleted=0,partial=0,ties=0,hybridChecks=0;
 for(const [n,m]of [[2,2],[2,3],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let tr=0;tr<5;tr++){
  const N=n+m,t=BigInt([3,6,9,12,22][tr]),p=Array.from({length:N},(_,i)=>BigInt(1+(mask+tr*(2*i+1)+i*i)%6));
  const edge=(i,j)=>i<n&&j>=n?Boolean(mask&(1<<(m*i+j-n))):j<n&&i>=n?!edge(j,i):false;
  const total=(w,faces)=>sum(faces.map(([i,j,k])=>w[i]*w[j]*w[k]));
  const D=(w)=>sum(w.map((pv,v)=>pv*max(0n,t-sum(w.map((x,j)=>edge(v,j)?x:0n)))**2n));
  const F=t**3n-max(0n,t-sum(p))**3n;
  const side=(Bside)=>{
   const B=Array.from({length:Bside?m:n},(_,i)=>i+(Bside?n:0)),A=Array.from({length:Bside?n:m},(_,i)=>i+(Bside?0:n));
   const u=(i)=>sum(A.filter(j=>edge(i,j)).map(j=>p[j]));
   const set=[];let W=0n;
   for(let h=0;h<B.length;h++)for(let k=h+1;k<B.length;k++){
    let i=B[h],j=B[k];W+=p[i]*p[j];
    if(u(i)>u(j)){const q=i;i=j;j=q;}
    for(const a of A)if(edge(i,a)&&edge(a,j))set.push([i,a,j]);
   }
   const V=3n*D(p)+6n*total(p,set);if(V<F)throw Error("One-type weighted block failed");
   let w=p.slice(),bmass=sum(B.map(i=>w[i]));
   while(bmass>t){const present=B.filter(i=>w[i]>0n),um=present.map(u).reduce(max),tops=present.filter(i=>u(i)===um);
    if(tops.length>1)ties++;const i=tops[0],h=min(w[i],bmass-t),old=3n*D(w)+6n*total(w,set);
    const debit=sum(set.filter(f=>f.includes(i)).map(f=>f.filter(j=>j!==i).reduce((s,j)=>s*w[j],1n)));
    let row=sum(A.filter(a=>edge(a,i)).map(a=>w[a]*sum(B.filter(j=>edge(j,a)).map(j=>w[j]))));
    if(debit<row)throw Error("Maximal-row cover debit failed");
    w[i]-=h;bmass-=h;steps++;if(w[i]===0n)deleted++;else partial++;
    if(3n*D(w)+6n*total(w,set)>old)throw Error("Finite maximal-row deletion raised cost");
   }
   return {value:total(p,set),B:sum(B.map(i=>p[i])),W};
  };
  const bs=side(true),as=side(false),faces=new Map();
  for(let a=0;a<n;a++)for(let c=a+1;c<n;c++)for(let b=n;b<N;b++)for(let d=b+1;d<N;d++){
   const cycle=edge(a,b)&&edge(b,c)&&edge(c,d)&&edge(d,a)?[a,b,c,d]:edge(a,d)&&edge(d,c)&&edge(c,b)&&edge(b,a)?[a,d,c,b]:null;
   if(cycle){const z=(mask+a+c+2*b+d+tr)%4,face=[cycle[z],cycle[(z+1)%4],cycle[(z+2)%4]];faces.set(face.join(","),face);}
  }
  const sorted=[...faces.values()],aab=total(p,sorted.filter(f=>f[0]<n)),abb=total(p,sorted.filter(f=>f[0]>=n));
  for(const [helper,own,other]of [[bs,abb,aab],[as,aab,abb]]){
   const q=max(0n,F-3n*D(p)-6n*own);
   if(q*q>36n*helper.B*helper.W*other||max(0n,helper.value-own)**2n>helper.B*helper.W*other)throw Error("Mixed completion transfer failed");hybridChecks++;
  }
  if(sum(p)<=t)small++;profiles++;
 }
 return {status:"EXACT_INTEGER_ONE_TYPE_BLOCK_AND_MIXED_TRANSFER_DIAGNOSTIC",weighted_profiles:profiles,small_total_profiles:small,one_type_inequalities:2*profiles,finite_deletion_steps:steps,full_deletions:deleted,partial_deletions_to_threshold:partial,tied_maximum_steps:ties,arbitrary_mixed_face_transfer_checks:hybridChecks};
}

console.log(JSON.stringify(oneTypeBlockDiagnostic(),null,2));
