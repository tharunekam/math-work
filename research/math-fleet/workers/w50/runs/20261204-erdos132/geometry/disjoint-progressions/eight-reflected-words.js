/* Positive-dimensional eight-color reflected equal-step words.
   Keep a raw word only when it can hold on a curve in the (d,S) shape plane. */
'use strict';
const {gcdZ,primitiveZ,nztrim}=require('../six-higher-model-nine-projection.js');
const {sf}=require('./five-height-norms.js');
function plus(a,b){return a.map((v,i)=>v+b[i]);}
function sc(a,n){return a.map(v=>v*n);}
const minus=(a,b)=>plus(a,sc(b,-1)),at=(a,d,s)=>a[0]+a[1]*d+a[2]*d*d+a[3]*s;
const U=[[1,0,0,1],[4,0,0,4],[0,0,1,0],[0,0,1,4],[4,-4,1,0],[4,4,1,0],[1,-2,1,1],[1,2,1,1]],D=[0,1,0,0],d2=[0,0,1,0];
function grade(){
 const bank=[],w=[];let isolated=0;function inspect(){
  const r=w.map(i=>U[i]),ar=minus(r[0],r[2]),br=minus(r[3],r[5]),P=plus(plus(ar,br),sc(D,4)),Y=minus(sc(ar,2),P);
  const rr=minus(plus(r[0],r[2]),sc(plus(r[1],U[0]),2)),bb=minus(plus(r[3],r[5]),sc(plus(r[4],U[0]),2));
  const both=[rr,bb],q=both.find(v=>v[3]);
  if(q){
   let identical=true;
   for(let d=0;d<=8&&identical;d++){
    const b=q[3],s=-(q[0]+q[1]*d+q[2]*d*d),ev=v=>b*(v[0]+d*v[1]+d*d*v[2])+s*v[3];
    const p=ev(P),y=ev(Y),f=4*(ev(r[4])-ev(r[1])-d*d*b)+d*p,
      g=s*(p*p-64*b*ev(r[1]))+b*y*y;
    if(!Number.isSafeInteger(g))throw Error('unsafe identity test');if(both.some(v=>ev(v))||f||g)identical=false;
   }if(!identical){isolated++;return;}bank.push({type:'graph',w:w.join(''),constraint:q,P,Y});return;
  }
  const vert=both.map(v=>nztrim(v.slice(0,3).map(BigInt))).filter(v=>v.length);
  if(vert.length){const g=sf(vert.reduce(gcdZ));if(g.length<=1){isolated++;return;}
   bank.push({type:'vertical',w:w.join(''),constraint:g.map(String),P,Y});return;
  }
  bank.push({type:'free',w:w.join(''),P,Y});
 }
 function dfs(){if(w.length===6){inspect();return;}for(let i=0;i<8;i++){w.push(i);dfs();w.pop();}}dfs();
 return {isolated,bank};
}
module.exports={U,grade};if(require.main===module)console.log(JSON.stringify(grade()));
