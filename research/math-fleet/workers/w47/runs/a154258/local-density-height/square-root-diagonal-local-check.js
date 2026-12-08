"use strict";
function verifySmall(){
 const rows=[];
 for(const [p,m] of [[2,1],[3,1],[5,2],[7,1],[11,1],[13,1],[17,1],[19,2]]){
  const f=[];let a=0,b=1;do {f.push(a);[a,b]=[b,(a+b)%p];}while(a!==0||b!==1);
  const vals=new Set();for(let i=0;i<f.length;i++){const t=2+12*i;vals.add((f[2*t%f.length]+f[t%f.length]**2)%p);}
  if(!m||vals.has((m*m+2)%p))throw Error("root class fails");
  rows.push({prime:p,period:f.length,root_class:m,shift_residues:[...vals].sort((a,b)=>a-b)});
 }return rows;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(verifySmall(),null,2));
