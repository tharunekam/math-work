"use strict";
function smallDictionaries(p=1000003,L=19) {
 const allowed={2:[1,11,13,17,19],3:[1,11,13,17,19],5:[1,5,11,13,17,19]};
 const result={};
 for(const k of [2,3,5])result[k]=allowed[k].map(()=>new Set());
 const a=new Int8Array(L+1),u=new Int32Array(L+1);a[0]=1;
 const current={2:"",3:"",5:""};
 function step(n){
   let drift=0;for(let j=1;j<n;++j)drift-=a[j]*u[n-j];
   for(const s of [-1,1]){
     a[n]=s;u[n]=((drift+n*s)%p+p)%p;
     const restore=[];
     for(const k of [2,3,5]){const i=allowed[k].indexOf(n);if(i<0)continue;
       const before=current[k],after=before+(i?",":"")+((k*u[n])%p);
       result[k][i].add(after);current[k]=after;restore.push([k,before]);
     }
     if(n<L)step(n+1);
     for(const [k,before] of restore)current[k]=before;
   }
 }
 step(1);const events=new Map();
 for(const k of [2,3,5])allowed[k].forEach((j,i)=>events.set(k*j,{k,i,set:result[k][i]}));
 return {events,result};
}
module.exports={smallDictionaries};
