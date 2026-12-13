const result=[];
for(let delta=0;delta<=1;delta++)for(let a=9;a<=10;a++){
 let b=21-a,ds=1+3*a-delta,dt=1+3*b-delta;
 let rows=0,minq=Infinity,maxq=-1,maxU=-1,minFull=Infinity,minEmpty=Infinity,minThreeS=Infinity,minThreeT=Infinity;
 for(let q=85-4*delta;q<=Math.min(87,3*ds,3*dt);q++){
  const ls=4*ds-q,lt=4*dt-q;
  for(let ns=Math.ceil(ls/3);ns<=ls;ns++)for(let nt=Math.ceil(lt/3);nt<=lt;nt++){
   const U=121-delta-q-ns-nt;if(U<0)continue;
   const fs=Math.max(0,ls-2*ns),ft=Math.max(0,lt-2*nt);
   const empty=Math.max(0,ns+nt-(110-2*delta-q));
   if(U>6+3*delta||fs+ft<18-6*delta+2*U||empty<5-2*delta)throw Error("bound");
   rows++;minq=Math.min(minq,q);maxq=Math.max(maxq,q);maxU=Math.max(maxU,U);minFull=Math.min(minFull,fs+ft);minEmpty=Math.min(minEmpty,empty);minThreeS=Math.min(minThreeS,Math.max(0,q-2*ds));minThreeT=Math.min(minThreeT,Math.max(0,q-2*dt));
  }
 }
 result.push(rows?{delta,a,b,rows,minq,maxq,maxU,minFull,minEmpty,minThreeS,minThreeT}:{delta,a,b,rows});
}
if(result.reduce((n,x)=>n+x.rows,0)!==400||result[0].rows!==0||result[2].minq!==81||result[2].maxq!==81)throw Error("unexpected case counts");
console.log(JSON.stringify(result,null,2));
