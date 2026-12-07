"use strict";
const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const [directory,source,cursors,mode]=process.argv.slice(2);
if(!directory || !source || !cursors || !["least","two"].includes(mode))
  throw Error("Pass W114 numerical directory, packet Lean file, cursor JSON, and least or two");
const lib=path.resolve(directory);
const {DegreeReader}=require(path.join(lib,"47-degree-replay.cjs"));
const {check:priceCheck}=require(path.join(lib,"high47.cjs"));
const read=new DegreeReader(fs.readFileSync(source,"utf8"),JSON.parse(fs.readFileSync(cursors,"utf8")));
const exact=function lowerHorizon(st,w) {
  if(w.terminal)return null;
  const d=BigInt(st.D),twoK=6n*3n**BigInt(st.c)*st.X.reduce((p,f)=>p*BigInt(f),1n);
  const z=BigInt(w.z),e=BigInt(w.e),scale=BigInt(w.scale),old=w.costs.map(BigInt),rate=BigInt(w.rate);
  const maximum=(a,b)=>a>b?a:b,minimum=(a,b)=>a<b?a:b;
  function at(h,emit) {
    const floor=(2n*scale+h-2n)/(h-1n);
    const prices=old.map(p=>maximum(floor,p)),priceRate=maximum(rate,floor);
    const charge=BigInt(st.c)*priceRate+prices.reduce((s,a)=>s+a,0n);
    const t=maximum(2097153n,minimum(h,6n*z-1n)),v=3n*((1n<<e)-2n),unit=1n<<100n;
    const den=t*v*scale*unit;
    const left=twoK*(den/t+8n*(den/v)+charge*(den/scale)+den/unit);
    const ok=left<(twoK-d)*den;
    if(emit)return {...w,H:String(h),rate:String(priceRate),costs:prices.map(String)};
    return ok;
  }
  let lo=2n,hi=BigInt(w.H);
  if(!at(hi,false))throw Error("Original budget is invalid");
  while(lo<hi){const mid=(lo+hi)/2n;if(at(mid,false))hi=mid;else lo=mid+1n;}
  if(!at(lo,false)||(lo>2n&&at(lo-1n,false)))throw Error("Binary boundary invalid");
  return at(lo,true);
};
const two=function lowerHorizon(st,w) {
  if(w.terminal)return null;
  const d=BigInt(st.D),twoK=6n*3n**BigInt(st.c)*st.X.reduce((p,f)=>p*BigInt(f),1n);
  const z=BigInt(w.z),e=BigInt(w.e),scale=BigInt(w.scale),old=w.costs.map(BigInt),rate=BigInt(w.rate);
  const maximum=(a,b)=>a>b?a:b,minimum=(a,b)=>a<b?a:b;
  function at(h,emit) {
    const floor=(2n*scale+h-2n)/(h-1n);
    const prices=old.map(p=>maximum(floor,p)),priceRate=maximum(rate,floor);
    const charge=BigInt(st.c)*priceRate+prices.reduce((s,a)=>s+a,0n);
    const t=maximum(2097153n,minimum(h,6n*z-1n)),v=3n*((1n<<e)-2n),unit=1n<<100n;
    const den=t*v*scale*unit;
    const left=twoK*(den/t+8n*(den/v)+charge*(den/scale)+den/unit);
    const ok=left<(twoK-d)*den;
    if(emit)return {...w,H:String(h),rate:String(priceRate),costs:prices.map(String)};
    return ok;
  }
  const bound=BigInt(w.H);
  for(const d of [32n,8n]) {
    const h=maximum(2n,bound/d); if(at(h,false)) return {...at(h,true),shrink_divisor:Number(d)};
  }
  return {...w,shrink_divisor:1};
};
const lowerHorizon=mode==="least"?exact:two;
const traverse=function sample(root,limit){
  [read.bit,read.byte,read.index,read.next]=root.cursor.slice();
  const stack=[[root.st,null]];let count=0,priced=0,terminal=0,shrank=0,whole=true;
  let totalOld=0n,totalNew=0n,oldBits=0,newBits=0,minimumRatio=1,maximumRatio=1;
  const commonRatios=[],largest=[],divisors={1:0,8:0,32:0};
  const position0=read.position();
  while(stack.length&&count<limit){
    const [st,parent]=stack.pop(),w=read.step(st,parent);count++;
    if(w.terminal){terminal++;continue}
    const shrunk=lowerHorizon(st,w);
    if(!priceCheck(st,shrunk))throw Error("Original proof checker rejected "+JSON.stringify(st));
    if(shrunk.shrink_divisor) divisors[shrunk.shrink_divisor]++;priced++;shrank+=BigInt(w.H)>BigInt(shrunk.H)?1:0;
    totalOld+=BigInt(w.H);totalNew+=BigInt(shrunk.H);
    oldBits+=BigInt(w.H).toString(2).length;newBits+=BigInt(shrunk.H).toString(2).length;
    const ratio=Number(w.H)/Number(shrunk.H);
    minimumRatio=Math.min(minimumRatio,ratio);maximumRatio=Math.max(maximumRatio,ratio);
    if(largest.length<5||ratio>largest.at(-1).ratio){
      largest.push({state:st,old_H:w.H,new_H:shrunk.H,z:w.z,ratio});
      largest.sort((a,b)=>b.ratio-a.ratio);if(largest.length>5)largest.pop();
    }
    commonRatios.push(ratio);
    for(let i=w.children.length-1;i>=0;i--)stack.push([w.children[i],w.z]);
  }
  commonRatios.sort((a,b)=>a-b);
  return {divisors,root:root.st,starting_cursor:position0,end_cursor:read.position(),complete:stack.length===0,count,priced,terminal,shrunk:shrank,sum_old_horizons:String(totalOld),sum_new_horizons:String(totalNew),old_horizon_bits:oldBits,new_horizon_bits:newBits,ratio_median:commonRatios[Math.floor(priced/2)],ratio_max:maximumRatio,largest};
};
const st={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
const verified=traverse({st,cursor:read.position()},400000);
assert(verified.complete);
assert.equal(verified.count,369516);
assert.equal(verified.priced,278368);
assert.equal(verified.terminal,91148);
assert.deepEqual(verified.end_cursor,[727682,46351,278368,-1]);
console.log(JSON.stringify(verified,null,2));
