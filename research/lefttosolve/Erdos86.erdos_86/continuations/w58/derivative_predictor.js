// node derivative_predictor.js
'use strict';
const assert=x=>{if(!x)throw Error('check failed');};
let graphs=0,squareFree=0,identityChecks=0,budgetChecks=0,singular=0;
const m=3,N=1<<m;
const idx=(x,i)=>i*(N/2)+(x&((1<<i)-1))+((x>>(i+1))<<i);
const ch=Array.from({length:N},(_,S)=>Array.from({length:N},(_,x)=>{
 let q=S&x,s=1;while(q){q&=q-1;s=-s;}return s;
}));
const pc=x=>{let z=0;while(x){z++;x&=x-1;}return z;};
for(let mask=0;mask<4096;mask++){
 const X=Array.from({length:m},(_,i)=>Array.from({length:N},(_,x)=>1-2*((mask>>idx(x,i))&1)));
 const mt=u=>u.reduce((a,b)=>a+b,0)/u.length;
 const walsh=u=>ch.map(t=>mt(t.map((c,x)=>c*u[x])));
 const ax=X.map(walsh),Y=[],bz=[],raw=[],b=mt(ax.map(row=>row[0]));
 let v=0,f=0,succ=0;
 for(let i=0;i<m;i++){
   const zij=[];for(let j=0;j<m;j++)if(j!==i){
     const z=X[j].map((s,x)=>s*X[j][x^(1<<i)]);zij.push(z);raw.push(walsh(z));bz.push(mt(z));
     for(let x=0;x<N;x++){
       const sides=[X[i][x],X[i][x^(1<<j)],X[j][x],X[j][x^(1<<i)]];
       if(sides.every(u=>u===1))v++;if(sides.every(u=>u===-1))f++;
       if(z[x]===X[i][x])succ++;
     }
   }
   Y.push(walsh(Array.from({length:N},(_,x)=>mt(zij.map(u=>u[x])))));
 }
 const count=m*(m-1)*N,r=mt(bz),D=2*(v-f)/count-b*(1+r);
 assert(Math.abs(succ/count-((1-b)/2+(v-f)/count))<1e-12);identityChecks++;
 for(let d=0;d<=3;d++){
   let A=0,L=0,C=0,Q=0;
   for(let i=0;i<m;i++){
     L+=(ax[i][0]-b)**2/m;
     for(let S=1;S<N;S++){
       if((S>>i)&1)continue;
       const t=pc(S)/(m-1);
       if(pc(S)<=d)L+=ax[i][S]**2/m;
       else if(t<1){A+=(1-t)*ax[i][S]**2/m;C+=Y[i][S]**2/(1-t)/m;}
       else {assert(!Y[i][S]);singular++;}
     }
   }
   for(const z of raw)for(let S=0;S<N;S++)if(pc(S)>d)Q+=z[S]**2/raw.length;
   assert(C<=Q+1e-10 && Math.abs(D)<=Math.sqrt(L)+Math.sqrt(A*C)+1e-10);
   assert(A<=(1+r)/2-b*b+1e-10);budgetChecks++;
 }
 graphs++;if(!f)squareFree++;
}
console.log(JSON.stringify({graphs,squareFree,identityChecks,budgetChecks,singular},null,2));
