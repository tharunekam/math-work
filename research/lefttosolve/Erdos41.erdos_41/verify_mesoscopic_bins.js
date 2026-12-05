// Deterministic exact arithmetic checks; run with Node.js.
function verify(){
 let seed=0x41b1, rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 let histogram=0, nontrivial=0, alignment=0, deletion=0, signed=0, cases=0;
 for(let trial=0;trial<5000;trial++){
   const J=5+rand(70), n=Array.from({length:J},()=>rand(20));
   const q=n.reduce((a,b)=>a+b,0);if(!q)continue;
   const E=BigInt(J*n.reduce((a,b)=>a+b*b,0)-q*q);
   for(let m=1;2*m+1<J;m++){
     const r=2*m+1;let C=0;for(let j=m+1;j<J-m;j++)C+=n[j]*n[j+m];
     const deficit=BigInt(J-r)*BigInt(q)**2n-BigInt(J)*E-BigInt(J)**2n*BigInt(C);
     if(deficit>0n){nontrivial++;check(deficit**2n<=4n*BigInt(q)**2n*BigInt(r)*BigInt(J)*E,"histogram bound")}
     histogram++;
   }
 }
 for(let trial=0;trial<400;trial++){
   const M=15+rand(160), W=1+rand(Math.floor(M/3)), B=Array.from({length:M},()=>rand(7)<2?1:0);
   const q=B.reduce((a,b)=>a+b,0);if(!q)continue;
   let cyc=0n;for(let a=0;a<M;a++){let v=0;for(let j=0;j<W;j++)v+=B[(a+j)%M];cyc+=BigInt(M*v-q*W)**2n}
   let all=0n,best=null;
   for(let a=0;a<W;a++){
     let err=0n;
     for(let i=a;i+W<=M;i+=W)err+=BigInt(M*B.slice(i,i+W).reduce((x,y)=>x+y,0)-q*W)**2n;
     all+=err;if(best===null||err<best.err)best={a,err};
   }
   check(all<=cyc&&best.err*BigInt(W)<=cyc,"alignment averaging");alignment++;
   const a=best.a,n=[];
   for(let i=a;i+W<=M;i+=W)n.push(B.slice(i,i+W).reduce((x,y)=>x+y,0));
   for(let trial2=0;trial2<12;trial2++){
     const start=rand(n.length), v=n.slice(start), s=v.map(x=>rand(x+1)), p=s.reduce((a,b)=>a+b,0);
     const e=v.reduce((a,x)=>a+BigInt(M*x-q*W)**2n,0n), vv=v.reduce((a,x)=>a+BigInt(x)**2n,0n);
     const ss=s.reduce((a,x)=>a+BigInt(x)**2n,0n);
     const D=BigInt(M)*ss-BigInt(q*W*p);
     check(D<=0n||D**2n<=vv*e,"deletion Cauchy");deletion++;
   }
 }
 function isB3(A){const S=new Set;for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){const t=A[i]+A[j]+A[k];if(S.has(t))return false;S.add(t)}return true}
 const sets=[[0,3,8,27,52,92,110,232,338,490,705,887,1188]];
 for(let trial=0;trial<100;trial++){
   let A=[];for(let t=0;t<400&&A.length<12;t++){const x=rand(2500);if(!A.includes(x)&&isB3([...A,x]))A.push(x)}
   sets.push(A.sort((a,b)=>a-b));
 }
 for(const A of sets){
   check(isB3(A),"B3 validation");
   for(let W=1;W<=120;W+=3){
     const occupied=new Set;
     let counted=0;
     const J=6+rand(20), M=J*W;
     for(let T=0;T<=A[A.length-1];T+=M){
       const bins=Array.from({length:J},()=>[]);
       for(const x of A)if(T<=x&&x<T+M)bins[Math.floor((x-T)/W)].push(x);
       for(const x of A){
         const m=Math.floor(x/W);if(m<1||2*m+1>=J)continue;
         for(let j=m+1;j<J-m;j++){
           counted+=bins[j].length*bins[j+m].length;
           for(const b of bins[j])for(const d of bins[j+m]){
             const y=x+b-d;
             check(x<b&&b<d&&Math.abs(y)<2*W,"exact no-wrap");
             check(!occupied.has(y),"signed uniqueness");occupied.add(y);signed++;
           }
         }
       }
     }
     check(occupied.size===counted&&counted<=4*W+1,"common window capacity");cases++;
   }
 }
 return {histogram,nontrivial,alignment,deletion,signed,cases};
}
console.log(JSON.stringify(verify()));
