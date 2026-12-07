import fs from "node:fs";
import {wallInputs,firstWallSetup,wallFirstProfiles,firstWallPredicate,directFirstRefill,eachWallOrder,boundaryPrefixEngine,pocketCache,cleanWallSlice,profileSlice} from "./wall-profiles.mjs";

const data=JSON.parse(fs.readFileSync(new URL("../case.json",import.meta.url),"utf8"));
const keys=data.residual, side=134, margin=16;
const roots=wallInputs(keys,side,margin),bank=firstWallSetup(keys,side,margin);
const mode=process.argv[2]??"first", start=Number(process.argv[3]??0), count=Number(process.argv[4]??roots.length), end=Math.min(roots.length,start+count);
if(mode==="first"){
  const records=roots.slice(start,end).map(r=>wallFirstProfiles(keys,side,margin,r,bank));
  console.log(JSON.stringify({start,count:records.length,total:records.reduce((a,r)=>a+r.total,0),passes:records.reduce((a,r)=>a+r.survivors,0)}));
}else if(mode==="single"){
  const pocket=pocketCache(keys,margin,2500,1);let total=0,saved=0;const counts=[];
  for(const r of roots.slice(start,end)){let n=0;eachWallOrder(r.codes,word=>{total++;if(pocket.consider(word,r.mask))n++;});counts.push(n);saved+=n;}
  console.log(JSON.stringify({start,total,saved,counts,pocket:pocket.stats()}));
}else if(mode==="paired"){
  const pocket=pocketCache(keys,margin,[40000,1500],2);const q=cleanWallSlice(keys,roots,start,count,bank,pocket);
  console.log(JSON.stringify({...q,cache:pocket.stats()}));
}else if(mode==="depth"){
  const solve=boundaryPrefixEngine(keys,side,margin,bank),depth=Number(process.argv[5]??16),budget=Number(process.argv[6]??350);
  console.log(JSON.stringify(profileSlice(keys,side,margin,roots,start,count,depth,budget,solve)));
}else if(mode==="positive"){
  const source=JSON.parse(fs.readFileSync(new URL("../../mixed-anchors-16.json",import.meta.url),"utf8"));let boards=0,controls=0,depthFour=0,recovered=0;
  for(const [idx,entry] of source.boards.entries()){
    const [,S,tiles]=entry;if(tiles.length>26||S>230)continue;const k=tiles.map(t=>t[0]).sort((a,b)=>a-b),outer=tiles.filter(([,x,y,w,h])=>!x||!y||x+w===S||y+h===S),m=Math.min(...outer.map(t=>t[0]));
    const pockets=pocketCache(k,m,350,2),solver=boundaryPrefixEngine(k,S,m,firstWallSetup(k,S,m));boards++;
    for(let g=0;g<4;g++){const dim=g&1?2:1,normal=3-dim;const edge=tiles.filter(t=>g&2?t[normal]+t[normal+2]===S:t[normal]===0).sort((a,b)=>a[dim]-b[dim]);const codes=edge.map(t=>2*k.indexOf(t[0])+t[2+dim]-t[0]),mask=edge.reduce((v,t)=>v|1<<k.indexOf(t[0]),0);if(!pockets.consider(codes,mask))throw Error("lost a real pocket");controls++;
      if(idx%12===0){const state=solver.solve(codes,4,600).state;if(state==="impossible")throw Error("lost a real prefix");depthFour++;recovered+=Number(state==="prefix");}
    }
  }console.log(JSON.stringify({boards,controls,depthFour,recovered}));
}else throw Error("expected first, single, paired, depth or positive");
