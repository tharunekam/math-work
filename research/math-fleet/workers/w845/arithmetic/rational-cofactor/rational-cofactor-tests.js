"use strict";
const {decide,verify}=require("./rational-cofactor");
function direct(N,D,h,blocks) {
 const b=[];
 for(let i=0;i<h*blocks;i++){
  let v=BigInt(N[i]??0);
  for(let j=1;j<=i&&j<D.length;j++)v-=BigInt(D[j])*b[i-j];
  b.push(v);
 }
 const a=[];
 function extend(q) {
  if(q===blocks)return true;
  for(const s of q===0?[1n]:[1n,-1n]){
   a[q]=s;let ok=true;
   for(let r=0;r<h;r++){
    let v=0n;for(let j=0;j<=q;j++)v+=a[j]*b[h*(q-j)+r];
    if(v < -1n || v>1n){ok=false;break;}
   }
   if(ok&&extend(q+1))return true;
  }
  return false;
 }
 return extend(0);
}
let rand=18528;function next(){rand=(Math.imul(1664525,rand)+1013904223)>>>0;return rand;}
let positives=0,finite=0,larger=0,unknown=0;
for(let i=0;i<1600;i++) {
 const N=[1],D=[1],a=next()%7,b=next()%7,h=next()%5+1;
 for(let j=0;j<a;j++)N.push(next()%3-1);
 for(let j=0;j<b;j++)D.push(next()%3-1);
 const result=decide(N,D,h,1600);
 if(result.result==="possible"){
  if(!verify(N,D,h,result)||!direct(N,D,h,12))throw Error("invalid positive");
  const fake=JSON.parse(JSON.stringify(result));fake.output.cycle[0]=2;
  if(verify(N,D,h,fake))throw Error("mutation accepted");
  positives++;
 } else if(result.result==="impossible"&&result.states<=15) {
  if(direct(N,D,h,result.states+2))throw Error("invalid obstruction");
  finite++;
 } else if(result.result==="unknown")unknown++;
 else larger++;
}
console.log(JSON.stringify({cases:1600,positives,direct_negative:finite,larger_negative:larger,unknown}));
