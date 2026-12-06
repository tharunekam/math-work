"use strict";
const {tailCertificate}=require("./sparse-inner-minors");
const known=new Map();
function anchorCut(placed,natural){
 const n=placed.length,start=n-6;
 if(n<22||n>36||start<=6)return null;
 // Only attempt exact anchors for a single adjacent change among labels 1..4.
 let a=0;
 for(let i=1;i<start;i++){
  if(placed[i]===i)continue;
  if(a||i>3||placed[i]!==i+1||placed[i+1]!==i)return null;
  a=i;i++;
 }
 if(a===0)return null;
 const key=[n,a,natural].join("/");
 if(!known.has(key)){
  const inner=Array.from({length:a+2},(_,i)=>i);
  [inner[a],inner[a+1]]=[inner[a+1],inner[a]];
  const r=tailCertificate(n,inner,start);
  known.set(key,r.decreasing&&BigInt(r.base)>BigInt(natural));
 }
 return known.get(key)?a:null;
}
module.exports={anchorCut};
