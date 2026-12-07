function checkFourthMoment() {
 const square=(x)=>x*x;
 let models=0,thresholds=0,underHalf=0,momentBoxes=0,covered=0,integerRows=0;
 const bySplit={};
 for(const [m,n]of [[2,2],[2,3],[3,3]]){
  const k=m+n,vertices=Array.from({length:k},(_,i)=>i),left=vertices.slice(0,m),right=vertices.slice(m);
  for(let bits=0;bits<(1<<(m*n));bits++){
   const arc=(i,j)=>i<m&&j>=m?!!(bits&(1<<(i*n+j-m))):i>=m&&j<m?!((bits>>(j*n+i-m))&1):false;
   const squares=[];
   for(const i of left)for(const j of left)if(i<j)for(const x of right)for(const y of right)if(x<y&&arc(i,x)!==arc(j,x)&&arc(i,y)!==arc(j,y)&&arc(i,x)!==arc(i,y))squares.push([i,j,x,y]);
   const universe=[];
   const paths=squares.map(q=>q.map(removed=>{
    const triple=q.filter(v=>v!==removed).sort((a,b)=>a-b),key=triple.join(",");
    let index=universe.findIndex(item=>item.join(",")===key);
    if(index<0){index=universe.length;universe.push(triple);}
    return index;
   }));
   for(let sample=0;sample<8;sample++){
    const p=vertices.map(i=>BigInt(sample===0?1:1+((bits*(i+2)+sample*(i*i+3*i+11)+i*(sample+7))%5)));
    const sum=values=>values.reduce((a,b)=>a+b,0n),A=sum(left.map(i=>p[i])),B=sum(right.map(i=>p[i])),L=A+B;
    const U=vertices.map(i=>sum(vertices.filter(j=>arc(i,j)).map(j=>p[j]))),Q=sum(squares.map(q=>q.reduce((a,j)=>a*p[j],1n)));
    const cost=universe.map(f=>f.reduce((a,j)=>a*p[j],1n));
    const choose=(picked)=>{
     const open=paths.find(f=>f.every(idx=>!(picked&(1<<idx))));
     if(!open)return 0n;
     let best=null;
     for(const idx of open){const ans=cost[idx]+choose(picked|(1<<idx));if(best===null||ans<best)best=ans;}
     return best;
    };
    const M=choose(0);models++;
    for(let t=1n;t<=(A<B?A:B);t++){
     const r=U.map(u=>u<t?t-u:0n),e=U.map(u=>u>t?u-t:0n);
     const ZA=sum(left.map(i=>p[i]*r[i])),ZB=sum(right.map(i=>p[i]*r[i])),Z=ZA+ZB;
     const DA=sum(left.map(i=>p[i]*square(r[i]))),DB=sum(right.map(i=>p[i]*square(r[i]))),D=DA+DB;
     const TA=sum(left.map(i=>p[i]*e[i])),TB=sum(right.map(i=>p[i]*e[i])),T=TA+TB;
     if(A*B!==t*L-Z+T)throw new Error("Full edge mass identity");
     for(const [row,col,X,Zr,Zc,Tr,Tc,Dc]of [[left,right,A,ZA,ZB,TA,TB,DB],[right,left,B,ZB,ZA,TB,TA,DA]]){
      let card=0n,spread=0n,dist=0n;
      for(const i of row)for(const j of row){
       const delta=sum(col.filter(a=>arc(i,a)!==arc(j,a)).map(a=>p[a]));
       card+=p[i]*p[j]*delta;spread+=p[i]*p[j]*square(delta);dist+=p[i]*p[j]*square(U[i]-U[j]);
      }
      const cross=sum(col.map(j=>p[j]*U[j]*(X-U[j])));
      const W=sum(col.map(j=>p[j]*e[j]*(X-U[j])));
      const expected=X*(square(t)-Z)+(X-t)*Zr+t*Tr+t*Zc-Dc+W;
      if(card!==2n*cross||spread-dist!==8n*Q||cross!==expected)throw new Error("Pair difference or overflow identity");
      if(square(card)>square(X)*spread)throw new Error("Cauchy");
      integerRows+=4;
     }
     if(T!==0n)continue;
     thresholds++;
     if(Q>t*M)throw new Error("Missing-face completion capacity");
     covered++;
     if(Z>square(t))continue;
     momentBoxes++;
     const Arow=8n*Q+2n*A*DA-2n*square(ZA)-4n*square(square(t)-Z);
     const Brow=8n*Q+2n*B*DB-2n*square(ZB)-4n*square(square(t)-Z);
     if(Arow<0n||Brow<0n)throw new Error("Row or column fourth-moment bound");
     const rhs=4n*L*square(square(t)-Z)+(3n*t*L-2n*A*B)*D+2n*(B*square(ZA)+A*square(ZB));
     if(t*L*(3n*D+8n*M)<rhs)throw new Error("Combined fourth-moment lower bound");
     if(2n*Z<square(t)){
      underHalf++;bySplit[m+"x"+n]=(bySplit[m+"x"+n]??0)+1;
      if(3n*D+8n*M<=t*t*t)throw new Error("Stationary violation criterion");
     }
    }
   }
  }
 }
 if(!underHalf||Object.keys(bySplit).length<3)throw new Error("Vacuous test population");
 return {status:"EXACT_CAPPED_OUTDEGREE_FOURTH_MOMENT_DIAGNOSTIC",weighted_orientation_instances:models,
  tested_capped_thresholds:thresholds,tested_missing_capacity:covered,nonnegative_target_moment_certificates:momentBoxes,
  strict_half_moment_cases:underHalf,strict_half_moment_cases_by_split:bySplit,
  checked_pair_spread_cauchy_and_general_overflow_identities:integerRows};
}

console.log(JSON.stringify(checkFourthMoment(),null,2));
