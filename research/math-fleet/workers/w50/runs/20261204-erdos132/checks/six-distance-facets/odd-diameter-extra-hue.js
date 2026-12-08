'use strict';
function masks(assert){
 const rows=[];
 for(let k=3;k<=10;k++){
  const n=2*k+1;let surviving=0;
  for(let mask=1;mask<(1<<n)-1;mask++){
   const bit=i=>(mask>>(i%n))&1;let types=0;
   for(let i=0;i<n;i++)types|=1<<(bit(i)+bit(i+k));
   if(types!==3&&types!==6)continue;
   const high=types===3?0:1;let ok=true;
   for(let i=0;i<n&&ok;i++)if(bit(i)+bit(i+k)!==high)
    for(let j=1;j<k;j++)if(bit(i+j)){ok=false;break;}
   if(!ok)continue;
   assert.equal(mask&(mask-1),0);surviving++;
  }
  assert.equal(surviving,n);rows.push({n,mixedMasksTested:(1<<n)-2,survivingSingleLongSide:surviving});
 }
 for(let k=5;k<=10;k++){
  const n=2*k;let checked=0;
  // Every E contains at most one start of each opposite pair. A possible
  // exception at step two forces the preceding k-2 starts into E.
  let bound=1;for(let i=0;i<k;i++)bound*=3;
  for(let t=0;t<bound;t++){
   let x=t,e=0;for(let i=0;i<k;i++,x=Math.floor(x/3)){if(x%3)e|=1<<(i+(x%3===2?k:0));}
   const P=[];for(let i=0;i<n;i++){let got=true;for(let j=0;j<k-2;j++)if(!(e>>( (i-j+n)%n)&1)){got=false;break;}if(got)P.push(i);}
   assert(Array.from({length:n},(_,j)=>j).some(a=>P.every(i=>(i-a+n)%n<3)));checked++;
  }
  assert.equal(checked,3**k);rows.push({n,oppositeFreeDiameterMasks:checked,stepTwoExceptionsInThreeConsecutive:true});
 }
 return rows;
}
console.log(JSON.stringify(masks(require('node:assert/strict')),null,2));
