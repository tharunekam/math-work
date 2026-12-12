// Exhaustive integer-scaled first-variation test for ordered interval supports.
// Run: node ordered-interval-check.js
"use strict";
function check(){
 let pairs=0,inversions=0,equalities=0,rows=0,privateRows=0,sharedRows=0;
 for(let k=2;k<=12;k++){
  for(let l1=0;l1<k;l1++)for(let r1=l1+1;r1<k;r1++)
  for(let l2=l1;l2<k;l2++)for(let r2=Math.max(l2+1,r1);r2<k;r2++){
   if(l1===l2&&r1===r2)continue;
   pairs++;
   // Physical chord slope i; slopes a,b are doubled integers.
   for(let a=2*l1+1;a<2*r1;a++)for(let b=2*l2+1;b<2*r2;b++){
    if(a<b)continue;
    if(a===b)equalities++; else inversions++;
    for(let i=0;i<k;i++){
     const f=l1<=i&&i<=r1,g=l2<=i&&i<=r2;
     if(!f&&!g)continue;
     const value=(f?2*i-a:0)-(g?2*i-b:0);
     const neutral=f&&g&&a===b;
     if(neutral?value!==0:value>=0)throw Error(JSON.stringify({k,l1,r1,l2,r2,a,b,i,value}));
     rows++;if(f&&g)sharedRows++;else privateRows++;
    }
   }
  }
 }
 return {pairs,inversions,equalities,rows,privateRows,sharedRows,passed:true,scope:"exact doubled-integer scalar first variation, not geometry or Lean"};
}
if(typeof module!=="undefined")console.log(JSON.stringify(check(),null,2));
