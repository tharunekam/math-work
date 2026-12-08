"use strict";
const {characteristicModel}=require("./load-characteristic-model.js");
const {buildProblem}=require("./replay-orientations.js");
const {makeBoxCaps}=require("./torus-characteristic-bounds.js");
const {exactSplit}=require("./torus-split-screen.js");
function highOrderData(P,B){
 const groups=[],caps=[];
 for(let mask=1;mask<2**P.length;mask++){const S=P.filter((_,i)=>mask&1<<i);if(S.length<7)continue;
  const D=S.reduce((a,b)=>a*b,1),phi=S.reduce((a,b)=>a*(b-1),1),rec={S};
  const modes=[1,3].map(mode=>{const n=D*mode,hits=exactSplit(S,mode,B,false),b=exactSplit(S,mode,B,true);
   if(JSON.stringify(hits)!==JSON.stringify(b))throw Error("high-order characteristic screen");
   const floorLog=BigInt(2*n+1).toString(2).length-1;
   rec["mode"+mode]=Math.floor((20+7*phi*(mode===3?2:1))/(10*floorLog));
   return {mode,lower:B*n,hits};});groups.push({support:S,modes});caps.push(rec);
 }return {caps,groups};
}
function fullFrontiers(pack,P,extra){
 const points={},cap=makeBoxCaps();
 for(let mask=1;mask<2**P.length;mask++){const U=P.filter((_,i)=>mask&1<<i);if(U.length!==6)continue;
  for(const j of [0,1,2,3,4,5]){const p=j%3===0?0:1,c=buildProblem(pack.data,p,U,U,[],j,true,true);
   for(const s of [...c.pair,...c.higher]){const key=p+"/"+c.supports[s].join(","),shape=c.points[s].map(v=>v.map(n=>{
     if(!Number.isSafeInteger(n)||n<0)throw Error("unsafe lower-support vertex");return String(n);}));
    if(points[key]&&JSON.stringify(points[key])!==JSON.stringify(shape))throw Error("phase or support embedding");points[key]=shape;}
  }
 }
 for(const g of extra.groups){const r=extra.caps.find(v=>v.S.join(",")===g.support.join(",")),D=g.support.reduce((a,b)=>a*b,1);
  for(const j of [0,1,2,3,4,5]){const p=j%3===0?0:1;let side=0n,joint=0n;
   for(const m of g.modes){const base=cap(D,D,m.mode,j,m.lower,false),exc=m.hits.map(q=>cap(D,D,m.mode,j,q,true)),n=r["mode"+m.mode];
    for(const k of ["side","joint"]){const val=BigInt(n)*BigInt(base[k])+exc.map(a=>BigInt(Math.max(0,a[k]-base[k]))).sort((a,b)=>a>b?-1:a<b?1:0).slice(0,n).reduce((a,b)=>a+b,0n);
     if(k==="side")side+=val;else joint+=val;}}
   const t=joint<2n*side?joint:2n*side,a=t<side?t:side,b=t-a,key=p+"/"+g.support.join(","),
   shape=(a===b?[[a,b]]:[[b,a],[a,b]]).map(v=>v.map(String));if(points[key]&&JSON.stringify(points[key])!==JSON.stringify(shape))throw Error("high phase");points[key]=shape;
  }
 }
 return points;
}
module.exports={highOrderData,fullFrontiers};
if(require.main===module){const path=require("node:path"),fs=require("node:fs"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),P=read("support-and-singletons.json").vertices,z=highOrderData(P,16384);
 if(JSON.stringify(z)!==JSON.stringify(read("seven-eight-order-data.json")))throw Error("high order input");
 const a=fullFrontiers(characteristicModel(read),P,z),b=read("all-eight-frontiers.json");for(const k of new Set([...Object.keys(a),...Object.keys(b)]))if(JSON.stringify(a[k])!==JSON.stringify(b[k]))throw Error("region "+k);console.log(Object.keys(a).length);}
