"use strict";

/** Check a punctured-interval witness directly on physical site membership.
 * The replay enumerates increasing selections in the interval complement
 * and searches for a forbidden size. It uses no packed geometry table.
 */
function verifyInterval(word,goal,certificate,caps) {
  const {a,n,cap}=certificate;
  if(!Number.isSafeInteger(word)||word<0||word>=2**45||
     !Number.isInteger(a)||!Number.isInteger(n)||a<0||n<1||a+n>45||
     n>29||cap!==caps[n]||cap>goal)throw Error("invalid interval or left half");
  const held=new Uint8Array(90);
  for(let p=0;p<45;p++)held[p]=Math.floor(word/2**p)%2;
  function completes(p) {
    for(let d=1;3*d<=p;d++)if(held[p-d]&&held[p-2*d]&&held[p-3*d])return true;
    return false;
  }
  for(let p=0;p<45;p++)if(held[p]&&completes(p))throw Error("left AP");
  const outer=[];
  for(let p=45;p<90;p++)if((p<45+a||p>=45+a+n)&&!completes(p))outer.push(p);
  let nodes=0;
  function visit(from,remaining) {
    nodes++;
    if(remaining===0)return true;
    for(let j=from;j+remaining<=outer.length;j++){
      const p=outer[j];
      if(completes(p))continue;
      held[p]=1;
      const found=visit(j+1,remaining-1);
      held[p]=0;
      if(found)return true;
    }
    return false;
  }
  if(visit(0,goal-cap+1))throw Error("incompatible interval witness");
  return {all_sites:90,complement:outer.length,search_nodes:nodes};
}
module.exports={verifyInterval};