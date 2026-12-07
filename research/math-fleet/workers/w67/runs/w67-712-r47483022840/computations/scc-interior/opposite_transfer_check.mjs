function verifyTransfer() {
 let models=0,directions=0,strictCases=0,openBounds=0;
 const sum=(vs,f)=>vs.reduce((a,v)=>a+f(v),0n);
 for(const [m,n]of [[2,2],[2,3],[3,3]]){
  const vertices=Array.from({length:m+n},(_,i)=>i);
  for(let mask=0;mask<(1<<(m*n));mask++){
   const edge=(i,j)=>i<m&&j>=m?!!(mask&(1<<(n*i+j-m))):i>=m&&j<m?!((mask>>(n*j+i-m))&1):false;
   const faces=[];
   for(let i=0;i<m+n;i++)for(let j=i+1;j<m+n;j++)for(let k=j+1;k<m+n;k++){
    const f=[i,j,k];if(((i+2*j+5*k+mask)%3)!==0&&f.some(a=>f.some(b=>edge(a,b)&&f.some(c=>edge(b,c)))))faces.push(f);
   }
   const base=vertices.map(i=>BigInt(1+(mask*(i+1)+i*i)%4));
   for(const t of [2n,4n,7n,9n]){
    const evaluate=p=>{
     const out=vertices.map(i=>sum(vertices.filter(j=>edge(i,j)),j=>p[j])),r=out.map(u=>u<t?t-u:0n);
     const M=faces.reduce((z,f)=>z+f.reduce((v,j)=>v*p[j],1n),0n);
     const P=3n*sum(vertices,i=>p[i]*r[i]*r[i])+8n*M;
     const grad=vertices.map(i=>3n*r[i]*r[i]-6n*sum(vertices.filter(j=>edge(j,i)),j=>p[j]*r[j])+
       8n*faces.filter(f=>f.includes(i)).reduce((z,f)=>z+f.filter(j=>j!==i).reduce((v,j)=>v*p[j],1n),0n));
     return {out,r,P,grad};
    };
    const original=evaluate(base);models++;
    for(const i of vertices)for(const j of vertices)if((i<m)!==(j<m)){
     const p=base.slice(),shift=p[i];p[i]=0n;p[j]+=shift;
     const tail=edge(i,j)?i:j;
     const derivative=original.grad[j]-original.grad[i];
     const pair=faces.filter(f=>f.includes(i)&&f.includes(j)).reduce((s,f)=>s+base[f.find(v=>v!==i&&v!==j)],0n);
     const charged=sum(vertices.filter(v=>edge(v,i)),v=>p[v])+sum(vertices.filter(v=>edge(v,j)&&original.r[v]>0n),v=>p[v]);
     const change=evaluate(p).P-original.P-shift*derivative;
     const bound=shift*shift*(3n*charged+6n*original.r[tail]-8n*pair);
     if(change>bound)throw new Error("Transfer bound failed");
     if(change<bound)openBounds++;
     directions++;
     if(original.r[i]>0n&&original.r[j]>0n){
      const ni=sum(vertices.filter(v=>edge(v,i)),v=>base[v]),bj=sum(vertices.filter(v=>edge(v,j)&&original.r[v]>0n),v=>base[v]);
      if(charged!==ni+bj+(edge(i,j)?-shift:shift))throw new Error("Strict endpoint correction failed");
      strictCases++;
     }
    }
   }
  }
 }
 return {status:"EXACT_OPPOSITE_TRANSFER_DIAGNOSTIC",weighted_orientations_and_thresholds:models,
  compared_full_objective_and_first_derivative:directions,strict_endpoint_specializations:strictCases,nonsharp_upper_bounds:openBounds};
}

console.log(JSON.stringify(verifyTransfer(),null,2));
