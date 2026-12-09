"use strict";
function audit(){
 const ck=(b,m)=>{if(!b)throw Error(m)},mod=(a,p)=>((a%p)+p)%p;
 const primes=[2n,3n,5n,7n,11n],abs=x=>x<0n?-x:x;
 function smooth(x,P){ck(x!==0n,"zero signature undefined");x=abs(x);let q=1n;for(const p of P)while(x%p===0n){x/=p;q*=p}return q}
 let families=0,rows=0,indices=0,retained=0,phaseChecks=0,crtCounts=0,signatureChecks=0,crossRaw=0,nonMultipleStarts=0,negativeControls=0;
 for(let c=0;c<36;c++){
   const P=primes.slice(0,2+c%4),L=64+2*(c%5);
   const ref=(c%3===0?-(10n**45n):c%3===1?10n**45n:0n)+BigInt(c);
   const D=[16n*13n,9n*17n,25n*19n,8n*9n*13n,49n*17n,121n*19n,32n*23n,27n*13n];
   const raw=new Map(),keep=new Map();
   for(let r=0;r<D.length;r++){
     const d=D[r],q=smooth(d,P),e=d/q;
     for(const p of P)ck(e%p!==0n,"rough normalized step");
     const u=r%3===0?0n:BigInt((r+1)*(c-18));
     const start=ref+q*u;if(mod(start-ref,d)!==0n)nonMultipleStarts++;
     ck(mod(start-ref,q)===0n,"compatible phase");rows++;
     const forbidden=P.map(p=>{let a=[];for(let j=0n;j<p;j++)if(mod(u+j*e,p)===0n)a.push(j);ck(a.length===1,"unique forbidden class");return a[0]});
     for(let j=0;j<L;j++){
       const v=u+BigInt(j)*e,x=ref+q*v;indices++;
       if(raw.has(x)&&raw.get(x)!==q)crossRaw++;else raw.set(x,q);
       const good=P.every((p,i)=>{phaseChecks++;ck((mod(v,p)===0n)===(mod(BigInt(j),p)===forbidden[i]),"residue conversion");return mod(v,p)!==0n});
       if(!good)continue;
       retained++;ck(v!==0n&&smooth(x-ref,P)===q,"exact entire smooth part");signatureChecks++;
       ck(!keep.has(x)||keep.get(x)===q,"disjoint retained signature");keep.set(x,q);
     }
     for(let mask=1;mask<(1<<P.length);mask++){
       const I=P.map((p,i)=>i).filter(i=>mask>>i&1),b=I.reduce((v,i)=>v*P[i],1n);
       let n=0;for(let j=0;j<L;j++)if(I.every(i=>mod(BigInt(j),P[i])===forbidden[i]))n++;
       ck(abs(BigInt(n)*b-BigInt(L))<b,"CRT remainder");crtCounts++;
     }
   }
   families++;
 }
 // Independent Varnavides finite double counts on actual modular progressions.
 let varnavidesCases=0,indexMasks=0,parameterPairs=0,richPairs=0,apInstances=0,distinctTriples=0,maxFibre=0,positiveCases=0;
 for(const M of [29,41,53])for(const R of [5,7,9])for(let kind=0;kind<5;kind++){
   const L=(M-1)/2,B=Array.from({length:L},(_,i)=>i).filter(i=>kind===0||kind===1&&i%3!==2||kind===2&&i%2===0||kind===3&&i%5!==0||kind===4&&(i*i+3*i+1)%7<4),S=new Set(B);
   let cap=0;for(let mask=0;mask<(1<<R);mask++){indexMasks++;let good=true,n=0;for(let i=0;i<R;i++)if(mask>>i&1){n++;for(let h=1;i+2*h<R;h++)if((mask>>(i+h)&1)&&(mask>>(i+2*h)&1))good=false}if(good)cap=Math.max(cap,n)}
   let hitSum=0,rich=0;const fibres=new Map();
   for(let a=0;a<M;a++)for(let b=1;b<M;b++){
     parameterPairs++;const row=Array.from({length:R},(_,i)=>(a+b*i)%M),hits=row.map(v=>S.has(v)),count=hits.filter(Boolean).length;hitSum+=count;
     let found=0;for(let i=0;i<R;i++)for(let h=1;i+2*h<R;h++)if(hits[i]&&hits[i+h]&&hits[i+2*h]){
       const [u,x,w]=[row[i],row[i+h],row[i+2*h]];
       ck(u!==w&&u+w===2*x,"integer lift");const key=[u,x,w].join(",");fibres.set(key,(fibres.get(key)||0)+1);found++;apInstances++;
     }
     if(count>cap){rich++;richPairs++;ck(found>0,"rich index progression");}
   }
   ck(hitSum===B.length*R*(M-1),"exact incidence average");
   for(const v of fibres.values()){ck(v<=R*R,"Varnavides fibre");maxFibre=Math.max(maxFibre,v)}
   ck(rich<=fibres.size*R*R,"rich-pair counting bound");distinctTriples+=fibres.size;if(rich>0)positiveCases++;varnavidesCases++;
 }
 ck((2*4-0-1)%7===0&&2*4!==0+1,"short-modulus wrap control");negativeControls++;
 ck(crossRaw>0&&nonMultipleStarts>0&&positiveCases>0,"coverage");
 return {families,rows,indices,retained,phaseChecks,crtCounts,signatureChecks,crossRaw,nonMultipleStarts,varnavidesCases,indexMasks,parameterPairs,richPairs,apInstances,distinctTriples,maxFibre,positiveCases,negativeControls,failures:0};
}
console.log(JSON.stringify(audit(),null,2));
