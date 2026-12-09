'use strict';
const assert=require('node:assert/strict');
const {field}=require('../rigid-three-physical/cyclotomic-pin-incidence.js');
const {grade}=require('../rigid-three-physical/quadratic-pin-incidence.js');
function shallow(model,M){
 const K=field(M.torsion),{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0),slots=M.pins.map(x=>x[1]);
 const all=grade(model,slots,{prime:0,phase:0},K,false,false,{oldCount:4,coordinatePolynomials:true});
 const map=new Map(),keys=f=>f.map(a=>a.toJSON()).join(';');
 for(let f of all){
  if(f.length===3&&zero(sub(mul(f[1],f[1]),mul(F(4),f[0]))))f=[div(f[1],F(2)),O];
  map.set(keys(f),f);
 }
 const polys=[...map.values()],actual=(a,b)=>{
  if(a.length>b.length)[a,b]=[b,a];
  const root=a.length===2?sub(Z,a[0]):zero(sub(a[1],b[1]))?null:div(sub(b[0],a[0]),sub(a[1],b[1]));
  if(root===null)return false;
  const evalK=(f,x)=>f.slice().reverse().reduce((s,t)=>add(mul(s,x),t),Z);
  return zero(evalK(a,root))&&zero(evalK(b,root));
 };
 const bad=[],m=M.torsion;
 for(let p=95001;p<430000;p++){
  if((p-1)%m)continue;let prime=true;for(let d=2;d*d<=p;d++)if(!(p%d)){prime=false;break;}if(!prime)continue;
  const mod=a=>((a%p)+p)%p,pow=(a,n)=>{let b=1;for(a=mod(a);n;n=Math.floor(n/2)){if(n%2)b=mod(a*b);a=mod(a*a);}return b;};
  let w;for(let x=2;;x++){w=pow(x,(p-1)/m);if(!Array.from({length:m-1},(_,i)=>i+1).some(k=>pow(w,k)===1))break;}
  const inv=a=>{if(!mod(a))throw Error('bad denominator');return pow(a,p-2);};
  let R;try{R=polys.map(f=>f.map(a=>K.specialize(a,w,p,mod,inv)));}catch(e){if(e.message==='bad denominator')continue;throw e;}
  let good=true,overlap=0;
  for(let i=0;i<R.length&&good;i++){
   const a=R[i];if(a.length===3&&!mod(a[1]*a[1]-4*a[0])){good=false;break;}
   for(let j=0;j<i;j++){
    let A=a,B=R[j];if(A.length>B.length)[A,B]=[B,A];
    if(A.length===2&&B.length===2){if(A[0]===B[0]){good=false;break;}continue;}
    let t;if(A.length===2)t=mod(-A[0]);else{
     const d=mod(A[1]-B[1]);if(!d){if(A[0]===B[0]){good=false;break;}continue;}
     // Evaluate the resultant at the cross-multiplied common root.
     const n=mod(B[0]-A[0]);if(mod(mod(n*n)+mod(A[1]*n)*d+mod(A[0]*d)*d))continue;
     t=mod(n*inv(d));
    }
    if(mod(t*t+B[1]*t+B[0]))continue;
    if(!actual(polys[i],polys[j])){good=false;break;}overlap++;
   }
  }
  if(!good){bad.push(p);continue;}
  const result=grade(model,slots,{prime:p,phase:w},K,false,false,{oldCount:4});
  return {model,order:m,coordinatePolynomials:polys,pairwiseDistinctPolynomials:polys.length,preservedCommonRoots:overlap,
   rejectedPrimes:bad,result};
 }
 throw Error('no faithful prime in range');
}
module.exports={shallow};
if(require.main===module){const fs=require('node:fs'),models=JSON.parse(fs.readFileSync('../center-four-rim/rigid-four-models.json'));
 console.log(JSON.stringify(models.map((m,i)=>shallow(i,m))));}
