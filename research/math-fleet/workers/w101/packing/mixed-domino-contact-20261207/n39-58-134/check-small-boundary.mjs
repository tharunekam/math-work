import fs from "node:fs";

function corridorFill(span,depth,available,pinned=[]){
 const cells=new Uint8Array(span*depth),used=new Set(),placed=[],profiles=[];
 for(const [k,x,y,w,h] of pinned){if(!available.includes(k)||used.has(k)||Math.min(w,h)!==k||w+h!==2*k+1||x<0||y<0||x+w>span||y>=depth)throw Error('invalid pinned slab tile');used.add(k);placed.push([k,x,y,w,h]);for(let j=y;j<Math.min(depth,y+h);j++)for(let i=x;i<x+w;i++){if(cells[j*span+i])throw Error('overlap');cells[j*span+i]=1;}} let nodes=0;
 function fill(){
   nodes++;const empty=cells.indexOf(0);
   if(empty<0){profiles.push(placed.filter(t=>t[2]===0).map(t=>[t[0],t[1],t[3],t[4]]));return;}
   const x=empty%span,y=(empty-x)/span;
   for(const k of available)if(!used.has(k))for(let w=k;w<=k+1;w++){
     const h=2*k+1-w;if(x+w>span)continue;
     const top=Math.min(depth,y+h);let free=true;
     for(let j=y;j<top&&free;j++)for(let i=x;i<x+w;i++)if(cells[j*span+i]){free=false;break}
     if(!free)continue;
     for(let j=y;j<top;j++)cells.fill(1,j*span+x,j*span+x+w);
     used.add(k);placed.push([k,x,y,w,h]);fill();placed.pop();used.delete(k);
     for(let j=y;j<top;j++)cells.fill(0,j*span+x,j*span+x+w);
   }
 }
 fill();return{profiles,nodes};
}

function tinyBoundaryCases(keys){
 const cases=[];
 function run(k,normal,minFlankHeight,description){
   const tangent=2*k+1-normal,available=keys.filter(v=>v!==k);
   const result=corridorFill(tangent,minFlankHeight-normal,available);
   cases.push({k,normal,tangent,minFlankHeight,description,...result});
 }
 for(const normal of [1,2])run(1,normal,normal+1,"All feasible boundary neighbors other than 1 have normal extent at least four.");
 run(4,4,5,"No boundary neighbor uses label 1. Every possible other neighbor therefore persists at the first refill row.");
 run(4,5,6,"Neither flank is boundary label 5 in orientation normal five. Every remaining eligible flank has normal extent at least six or is a board wall.");
 for(const normal of [5,6])run(5,normal,normal+1,"No adjacent boundary tile is label 4. Every eligible boundary neighbor then has normal extent at least eight.");
 for(const normal of [8,9])run(8,normal,16,"Neither boundary neighbor is label 4 or 5. Every eligible neighbor then has normal extent at least sixteen.");
 for(const q of cases){
   if(q.k===4&&q.normal===4){
      if(q.profiles.length!==1||JSON.stringify(q.profiles[0])!==JSON.stringify([[5,0,5,6]]))throw Error("unexpected refill for 4");
   }else if(q.k===5){
      if(!q.profiles.length||q.profiles.some(v=>!v.some(t=>t[0]===4)))throw Error("unexpected refill for 5");
   }else if(q.profiles.length)throw Error("unexpected filled corridor");
 }
 return cases;
}

function allRuns(keys){
 const trials=[],labels=[4,5,8];
 for(const a of labels)for(const b of labels)if(a!==b){
 const c=labels.find(k=>k!==a&&k!==b),order=[a,b,c];
 for(let bit=0;bit<8;bit++){
   let W=0;const pinned=order.map((k,i)=>{const t=k+((bit>>>i)&1),n=2*k+1-t,box=[k,W,0,t,n];W+=t;return box});
   const r=corridorFill(W,16,keys,pinned);
   if(r.profiles.length)throw Error("unexpected possible three-tile boundary run");
   trials.push({order,mask:bit,span:W,nodes:r.nodes});
 }}
 return trials;
}

const keys=JSON.parse(fs.readFileSync(new URL("case.json",import.meta.url),"utf8")).residual;
const controls=corridorFill(7,4,[3,4],[[3,0,0,3,4]]);
if(controls.profiles.length!==1)throw Error("positive corridor control failed");
console.log(JSON.stringify({localCases:tinyBoundaryCases(keys),threeTileRuns:allRuns(keys)},null,2));
