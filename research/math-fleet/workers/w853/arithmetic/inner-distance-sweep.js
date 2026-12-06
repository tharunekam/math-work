"use strict";
const {innerMinor}=require('./inner-minor');
const {distanceMinor}=require('./distance-minor');

function permutations(k) {
 const result=[],used=new Set(),order=[];
 function next() {
  if(order.length===k){result.push(order.slice());return;}
  for(let d=1;d<=k;d++)if(!used.has(d)){
    used.add(d);order.push(d);next();order.pop();used.delete(d);
  }
 }
 next();return result;
}
function scan(n,k) {
 if(k<2||k>=n)throw Error('require 2≤k<n');
 const normal=distanceMinor(n);
 let smallest=null,largest=null,minimumOrder=null,checked=0;
 for(const weights of permutations(k)){
   if(weights.every((w,i)=>w===i+1))continue;
   const difference=innerMinor(n,weights)-normal;
   if(smallest===null||difference<smallest){smallest=difference;minimumOrder=weights;}
   if(largest===null||difference>largest)largest=difference;
   checked++;
 }
 return {n,k,checked,smallest:String(smallest),largest:String(largest),minimumOrder};
}
module.exports={scan};
if(require.main===module)console.log(JSON.stringify(scan(...process.argv.slice(2).map(Number))));
