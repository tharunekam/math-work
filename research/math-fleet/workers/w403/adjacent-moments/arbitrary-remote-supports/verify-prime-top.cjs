'use strict';
const assert=require('node:assert/strict');

function verifyPrimeTop() {
 let seed=90123;
 const next=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 function baseMoment(d,weights,p){
   let row=Array(weights.length+1).fill(1);
   for(const x of weights)row=row.slice(0,-1).map((u,i)=>(u+(d+i)*x*row[i+1])%p);
   return row[0];
 }
 function polynomial(d,offsets,v,fixed,p) {
  const L=v.reduce((a,b)=>a+b),out=Array(L+1).fill(0),units=offsets.map(e=>Number((1n<<BigInt(e))%BigInt(p))),base=fixed.map(e=>Number((1n<<BigInt(e))%BigInt(p)));
  const lim=Math.min(v.length,p-d),E=Array.from({length:lim+1},()=>Array(L+1).fill(0));E[0][0]=1;
  for(let i=0;i<v.length;i++)for(let l=Math.min(lim,i+1);l>0;l--)for(let t=L;t>=v[i];t--)E[l][t]=(E[l][t]+units[i]*E[l-1][t-v[i]])%p;
  let fac=1;for(let l=0;l<=lim;l++){const a=fac*baseMoment(d+l,base,p)%p;for(let t=0;t<=L;t++)out[t]=(out[t]+a*E[l][t])%p;fac=fac*(d+l)%p;}
  return out;
 }
 const result={primeDegreeExact:0,exceptionalUpperBounds:0,minimumGroupTests:0,normalizedSupports:[]};
 for(let it=0;it<680;it++){
  const k=6+next(6),j=6+next(9),pick=n=>{const a=Array.from({length:35},(_,i)=>i+1);return Array.from({length:n},()=>a.splice(next(a.length),1)[0]);};
  const A=pick(k),B=pick(j),C=A.filter((_,i)=>i%2===0).map(x=>x+50),F=B.filter((_,i)=>i%3===0).map(x=>x+50);
  const S=A.map(()=>1+next(13)).sort((a,b)=>a-b),T=B.map(()=>1+next(11)).sort((a,b)=>a-b);
  for(const p of [3,5,7,11]){
   if(k>=p-1&&(k===p-1||S[k-p]<S[k-p+1])){
     const P=polynomial(1,A,S,C,p),top=S.slice(k-p+1).reduce((x,y)=>x+y,0);
     if(!P[top]||P.slice(top+1).some(Boolean))throw Error('ordinary prime degree');result.primeDegreeExact++;
   }
   if(j>=p-3){const P=polynomial(3,B,T,F,p),top=T.slice(j-p+3).reduce((x,y)=>x+y,0);
     if(P.slice(top+1).some(Boolean))throw Error('exceptional degree');result.exceptionalUpperBounds++;}
  }
 }
 for(let multiplicity=1;multiplicity<=7;multiplicity++)for(let signs=0;signs<=multiplicity;signs++){
   const sum=2*signs-multiplicity,e2=(sum*sum-multiplicity)/2;
   if(sum%3===0&&e2%3===0&&multiplicity%3!==0)throw Error('minimum group');
   result.minimumGroupTests++;
 }
 for(let v=2;v<=7;v++){let bits=1n;for(const a of [1,1,1,1,1,1,v])bits|=bits<<BigInt(a);
   if(bits!==(1n<<BigInt(7+v))-1n)throw Error('six-plus-one spectrum');
   result.normalizedSupports.push([v,6+v]);}
 return result;
}
module.exports={verifyPrimeTop};
if(require.main===module){const data=verifyPrimeTop();assert.deepEqual(data,require('./prime-top-check.json'));console.log(data);}
