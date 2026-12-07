'use strict';
const assert=require('node:assert/strict');
function run(){
 const graph=[];for(let c=1;c<4**3;c++){let m=c,Y=[];for(let i=0;i<3;i++){let v=m%4;m=Math.floor(m/4);if(v)Y.push([i,v-1])}graph.push(Y)}
 const mk=(x,y)=>x*64+y;
 let tests=0,maxRatio=0,sharpExample=0;
 for(let mask=1;mask<(1<<9);mask++){
   const V=[];for(let k=0;k<9;k++)if(mask&(1<<k))V.push([Math.floor(k/3),k%3]);
   for(let s=1;s<=2;s++){
     const w=new Set;
     if(s===1){for(const [x,y]of V)w.add(mk(x,y))}
     else{for(const [a,b]of V)for(const[c,d]of V)w.add(mk(a+c,b+d))}
     const W=[...w].map(v=>[Math.floor(v/64),v%64]);
     const diff=new Set;
     for(const [a,b]of W)for(const [c,d]of W)if(a===c&&b>d)diff.add(b-d);
     for(const Y of graph){
       const E=new Set;for(const [a,b]of W)for(const [c,d]of Y)E.add(mk(a+c,b+d));
       assert(2*diff.size*Y.length**2<=E.size**2);
       maxRatio=Math.max(maxRatio,2*diff.size*Y.length**2/E.size**2);tests++;
     }
   }
 }
 // Distinct 2-adic valuations show all positive differences of powers of 2 are distinct.
 for(let s=2;s<=24;s++){
   const y=Array.from({length:s},(_,i)=>2**i),ds=new Set;for(const a of y)for(const b of y)if(a>b)ds.add(a-b);
   assert.equal(ds.size,s*(s-1)/2);
   sharpExample=2*ds.size/(s*s);
 }
 return {configurations:tests,largestSmallGridRatio:maxRatio,singleColumn24SiteRatio:sharpExample};
}
if(typeof module!=='undefined' && module.exports){module.exports=run;if(require.main===module)console.log(JSON.stringify(run(),null,2));}