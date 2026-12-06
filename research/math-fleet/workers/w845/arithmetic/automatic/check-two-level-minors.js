'use strict';
// Replay a proposed integer minor by ordinary scalar Gaussian elimination.
// Each row is reduced modulo p before retention. Intermediate subtractions
// are exact Int32 values because the row length is 1036 and p=11.
const {ordinary}=require('./floor-lift.js');
function determinant(c){
 const {parity,period}=ordinary(),{g,p,independent:rs,columns:cs}=c,R=rs.length;
 if(R!==cs.length||new Set(rs).size!==R||new Set(cs).size!==R||R*(p-1)**2>=2**30)
   throw Error('invalid minor');
 const stored=[],mod=x=>(x%p+p)%p,inverse=[];
 for(let a=1;a<p;a++){for(let b=1;b<p;b++)if(a*b%p===1){inverse[a]=b;break;}}
 let det=1;
 for(let i=0;i<R;i++){
   const row=Int32Array.from(cs,n=>mod(parity[(g*n+rs[i])%period] -
     (c.shift ? parity[(g*(n+c.shift)+rs[i])%period] : 0)));
   for(let k=0;k<i;k++){
     const a=mod(row[k]);if(!a)continue;
     const prev=stored[k];for(let j=k+1;j<R;j++)row[j]-=a*prev[j];
   }
   const d=mod(row[i]);if(!d)return 0;
   det=det*d%p;
   for(let j=i;j<R;j++)row[j]=mod(row[j]*inverse[d]);
   stored.push(row);
 }
 return det;
}
module.exports={determinant};