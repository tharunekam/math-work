"use strict";
/*
Restore a thirteenth regular vertex of ordinary degree 39 and hole degree 2.
The parent has 132 ordinary triples and eight holes. Each of the twelve old
vertices finishes with signed degree 37+s, with the twelve slacks summing to 2,
and ordinary degree at least 39. These are the constraints for maximum deletion
132 after the high-deletion calculation. Parent records supply outgoing masks R
and nonfork hole masks H. A survivor is reconstructed, then checked for K4.

For an incoming set I and disjoint outgoing set O, the fork link at the new
vertex is the disjoint union of its outgoing clique and the old arcs based
at I. Let c_i be its degree there and x_i the number of new holes through i.
The final signed degree of i is oldSigned_i+11-c_i-2*x_i. Four hole endpoints
give at most three pairings. The last check tests every old ordinary triple.
*/
function twoHoleExtensions(parent, cfg={}) {
 const rows=parent.R, holes=parent.H, n=rows.length, full=(1<<n)-1;
 const newOrd=cfg.addedOrdinary??39, regular=cfg.minSigned??37, floor=cfg.minOrdinary??39, budget=cfg.oldSlack??2;
 const pc=new Uint8Array(full+1);
 for(let m=1;m<=full;m++)pc[m]=pc[m&(m-1)]+1;
 function verts(mask){const a=[];for(;mask;mask&=mask-1)a.push(31-Math.clz32(mask&-mask));return a;}
 const oldOrd=[],oldDeg=Array(n).fill(0),oldSigned=Array(n).fill(0),set=new Set(holes);
 if(set.size!==holes.length||rows.some((r,i)=>r&~(full^(1<<i))))throw Error("invalid rows/holes");
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((rows[i]>>j&1)&&(rows[j]>>i&1))throw Error("reciprocal arc");
 for(const h of holes)if(h<=0||h>full||pc[h]!==3)throw Error("invalid hole");
 for(let t=0;t<=full;t++)if(pc[t]===3){
   const v=verts(t),fork=v.some(i=>(rows[i]&(t^(1<<i)))===(t^(1<<i)));
   if(set.has(t)){if(fork)throw Error("marked fork");for(const i of v)oldSigned[i]--;continue;}
   if(fork)continue;
   oldOrd.push(t);for(const i of v){oldDeg[i]++;oldSigned[i]++;}
 }
 if(n===12&&newOrd===39&&(oldOrd.length!==132||holes.length!==8))throw Error("unexpected parent");
 const ordSet=new Set(oldOrd);
 for(let t=0;t<=full;t++)if(pc[t]===4&&verts(t).every(i=>ordSet.has(t^(1<<i))))throw Error("old tetrahedron");
 const out=rows.map(r=>pc[r]),incCost=new Uint16Array(full+1),incoming=Array.from({length:n},(_,i)=>rows.reduce((m,r,j)=>m|((r>>i&1)<<j),0));
 for(let m=1;m<=full;m++)incCost[m]=incCost[m&(m-1)]+out[31-Math.clz32(m&-m)];
 const want=n*(n-1)/2-newOrd-2, z={costMatches:0,degreeProfiles:0,holePairs:0,k4Free:0,example:null};
 function cover(I,O,edge){const [a,b]=verts(edge);return (edge&O)===edge||((I>>a&1)&&(rows[a]>>b&1))||((I>>b&1)&&(rows[b]>>a&1));}
 for(let I=0;I<=full;I++){
  if(incCost[I]>want)continue;
  const avail=full^I,base=oldSigned.map((v,i)=>v+n-1-regular-pc[incoming[i]&I]-((I>>i&1)?out[i]:0));
  for(let O=avail;;O=(O-1)&avail){
   const k=pc[O];
   if(k*(k-1)/2+incCost[I]===want){
    z.costMatches++;let odd=0,excess=0,ok=true;
    const d=[];
    for(let i=0;i<n;i++){const q=base[i]-((O>>i&1)?k-1:0);d.push(q);if(q<0||q>4+budget){ok=false;break;}odd+=q&1;excess+=q;}
    if(ok&&odd<=budget&&excess===8+budget){
     const x=[];
     function split(i,remain,slack){
      if(i<n){for(let v=0;v<=Math.min(2,remain,d[i]>>1);v++){
       const s=d[i]-2*v;if(s>slack||regular+s+oldDeg[i]-oldSigned[i]+v<floor)continue;
       x.push(v);split(i+1,remain-v,slack-s);x.pop();
      }return;}
      if(remain||slack)return;z.degreeProfiles++;const ends=x.flatMap((a,i)=>Array(a).fill(i)),seen=new Set();
      for(const j of [1,2,3]){
       const [a,b]=[ends[0],ends[j]], [c,e]=[1,2,3].filter(t=>t!==j).map(t=>ends[t]);
       if(a===b||c===e)continue;
       const e1=(1<<a)|(1<<b),e2=(1<<c)|(1<<e),key=Math.min(e1,e2)*(full+1)+Math.max(e1,e2);
       if(e1===e2||seen.has(key)||cover(I,O,e1)||cover(I,O,e2))continue;seen.add(key);z.holePairs++;
       if(oldOrd.some(t=>(t&e1)!==e1&&(t&e2)!==e2&&verts(t).every(j=>!cover(I,O,t^(1<<j)))))continue;
       z.k4Free++;if(!z.example)z.example={incoming:I,outgoing:O,holes:[e1,e2]};
      }
     }split(0,4,budget);
    }
   }
   if(O===0)break;
  }
 }return z;
}

function directTwo(parent,cfg){
 const n=parent.R.length, full=(1<<n)-1;
 const vs=x=>Array.from({length:n},(_,i)=>i).filter(i=>x>>i&1);
 const tr=Array.from({length:full+1},(_,i)=>i).filter(i=>vs(i).length===3),pairs=Array.from({length:full+1},(_,i)=>i).filter(i=>vs(i).length===2);
 const fork=(t,R)=>vs(t).some(i=>(R[i]&(t^(1<<i)))===(t^(1<<i)));
 const old=tr.filter(t=>!parent.H.includes(t)&&!fork(t,parent.R));
 let costMatches=0,holePairs=0,k4Free=0;
 for(let O=0;O<=full;O++)for(let I=0;I<=full;I++)if(!(O&I)){
  const L=pairs.filter(p=>{const [a,b]=vs(p);return !((p&O)===p||((I>>a&1)&&(parent.R[a]>>b&1))||((I>>b&1)&&(parent.R[b]>>a&1)));});
  if(L.length!==cfg.addedOrdinary+2)continue;costMatches++;
  for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){
   const om=L.filter((_,k)=>k!==i&&k!==j),hh=[L[i],L[j]];
   const e=parent.R.map((_,v)=>old.concat(om).filter(t=>t>>v&1).length),s=e.map((v,u)=>v-parent.H.concat(hh).filter(t=>t>>u&1).length-cfg.minSigned);
   if(Math.min(...s)<0||s.reduce((a,b)=>a+b,0)!==cfg.oldSlack||Math.min(...e)<cfg.minOrdinary)continue;holePairs++;
   if(old.every(t=>om.filter(p=>(t&p)===p).length!==3))k4Free++;
  }
 }return {costMatches,holePairs,k4Free};
}

function controls() {
 const assert=require("node:assert/strict"), triples=[7,11,13,14];
 function compare(parent,cfg){
   const actual=twoHoleExtensions(parent,cfg), expected=directTwo(parent,cfg);
   for(const k of Object.keys(expected))assert.equal(actual[k],expected[k]);
   return actual;
 }
 let count=0, accepts=0;
 for(let m=0;m<15;m++)for(let add=1;add<=4;add++)for(let min=-4;min<=2;min++){
   const H=triples.filter((t,i)=>!(m>>i&1)), E=4-H.length, budget=3*(E-H.length)+2*(add-2)-4*min;
   if(budget<0||budget>8)continue;
   accepts+=compare({R:[0,0,0,0],H},{addedOrdinary:add,minSigned:min,minOrdinary:1,oldSlack:budget}).k4Free;
   count++;
 }
 assert.deepEqual([count,accepts],[148,14784]);
 let state=145671;const rand=n=>(state=(Math.imul(state,1664525)+1013904223)>>>0)%n;
 let count2=0,good=0,bad=0,cost=0;
 for(let z=0;z<80;z++){
   const R=[0,0,0,0];
   for(let i=0;i<4;i++)for(let j=0;j<i;j++){const a=rand(3);if(a===1)R[i]|=1<<j;if(a===2)R[j]|=1<<i;}
   const neutral=triples.filter(t=>!R.some((r,i)=>(t>>i&1)&&(r&(t^(1<<i)))===(t^(1<<i))));
   const H=neutral.filter(()=>rand(4)===0);if(neutral.length-H.length===4)H.push(neutral[0]);
   for(let add=0;add<=4;add++){
     const cfg={addedOrdinary:add,minSigned:-10,minOrdinary:0,oldSlack:3*(neutral.length-2*H.length)+2*(add-2)+40};
     const ans=compare({R,H},cfg);cost+=ans.costMatches;good+=ans.k4Free;bad+=ans.holePairs-ans.k4Free;count2++;
   }
 }
 assert.deepEqual([count2,cost,good,bad],[400,6151,37718,7351]);
 return {unoriented:count,unorientedAccepted:accepts,oriented:count2,orientedAccepted:good,orientedRejectedK4:bad};
}
if(require.main===module){
 const fs=require("node:fs");
 console.log(JSON.stringify(controls()));
 for(const file of process.argv.slice(2)){
   const parents=JSON.parse(fs.readFileSync(file,"utf8"));
   const totals={costMatches:0,degreeProfiles:0,holePairs:0,k4Free:0},survivors=[];
   parents.forEach((parent,index)=>{
     const r=twoHoleExtensions(parent);
     for(const k of Object.keys(totals))totals[k]+=r[k];
     if(r.k4Free)survivors.push({index,example:r.example});
   });
   console.log(JSON.stringify({file,parents:parents.length,...totals,survivors}));
 }
}
module.exports={twoHoleExtensions,controls};
