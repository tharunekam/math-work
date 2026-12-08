/* Exact finite checks, not a proof of asymptotic density or a Lean certificate. */
const main = ()=>{
const assert=(b,m)=>{if(!b)throw Error(m)};
let seed=0x5e3c12d1; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
const counts={graphs:0,moves:0,inducedChecks:0,cores:0,coreRemovals:0,averages:0,triples:0,plantedCells:0,conflictEdges:0,crossBaseEdges:0,nativeCrossBaseEdges:0,equalSumEdges:0,assigned:0,rejections:0,recordReuse:0,siteReuse:0};
function partition(adj,d){
 let n=adj.length,D=Math.max(0,...adj.map(a=>a.length)),q=Math.ceil((D+1)/(d+1)),color=Array.from({length:n},()=>rand(q));
 while(true){let moved=false;
 for(let i=0;i<n;i++){let deg=Array(q).fill(0);for(let j of adj[i])deg[color[j]]++;if(deg[color[i]]>d){let c=deg.findIndex(x=>x<=d);assert(c>=0,"partition move");color[i]=c;counts.moves++;moved=true;}}
 if(!moved)break;}
 for(let i=0;i<n;i++){assert(adj[i].filter(j=>color[j]===color[i]).length<=d,"degree");counts.inducedChecks++;}
 let groups=Array.from({length:q},(_,c)=>color.map((x,i)=>x===c?i:-1).filter(i=>i>=0));let largest=groups.reduce((a,b)=>a.length>=b.length?a:b);assert(largest.length*q>=n,"size");return largest;
}
function core(cells,Z,W){
 let alpha=cells.length/(Z*W),active=cells.slice(),last=-1;
 while(last!==active.length){last=active.length;let dz=Array(Z).fill(0),dw=Array(W).fill(0);for(let [z,w] of active){dz[z]++;dw[w]++;}active=active.filter(([z,w])=>dz[z]>=alpha*W/4&&dw[w]>=alpha*Z/4);counts.coreRemovals+=last-active.length;}
 assert(active.length>=cells.length/2-1e-9,"core size");counts.cores++;
 return active;
}
for(let t=0;t<200;t++){
 let n=20+rand(65),adj=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rand(5)<2){adj[i].push(j);adj[j].push(i);}
 partition(adj,rand(9));counts.graphs++;
 let Z=8+rand(20),W=10+rand(30),cells=[];
 for(let z=0;z<Z;z++)for(let w=0;w<W;w++)if(rand(10)<(z<Z/3?1:7))cells.push([z,w]);
 core(cells,Z,W);
 let k=8+rand(24),r=1+rand(Math.floor(k/2)),g=r+rand(k-r+1);
 let f=1;for(let i=0;i<r;i++)f*=(g-i)/(k-i);assert(f+1e-12>=Math.pow((g-r+1)/k,r),"subset lower");counts.averages++;
}
function checkB3(A){
 const vals=new Set(A.map(String));assert(vals.size===A.length,"duplicate sites");
 const sums=new Set();
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
 let s=(A[i]+A[j]+A[k]).toString();assert(!sums.has(s),"planted triple collision");sums.add(s);counts.triples++;}
}
let power=1n;const basis=()=>{let p=power;power*=32n;return p};
const x=Array.from({length:7},basis);const y=x[0]+x[1]+x[2]+x[3]-x[4]-x[5]-x[6];
// y may be negative; translate old sites together, preserving every balanced equality.
const shift=basis(), filler1=basis(), filler2=basis();
const P=[[x[0]+shift,x[4]+shift],[x[1]+shift,x[5]+shift],[x[2]+shift,x[6]+shift],[x[3]+shift,y+shift],[filler1+shift],[filler2+shift]];
const W=[P.map(p=>p[0]),P.map(p=>p[p.length-1]),P.map((p,i)=>p[i===0?1:0])];
const S=W.map(w=>w.reduce((a,b)=>a+b,0n));assert(S[0]===S[1]&&S[0]!==S[2],"old equal sum");
const Z0=basis(),Z=[Z0,Z0+S[0]-S[2]];
const A=P.flat(), old=A.slice(),cells=[];for(let z=0;z<Z.length;z++)for(let w=0;w<W.length;w++)cells.push({z,w,u:Z[z]+S[w]});
const gaps=new Set();for(let a of old)for(let b of old)if(a!==b)gaps.add((a-b).toString());
const edges=Array.from({length:cells.length},()=>[]);
for(let i=0;i<cells.length;i++)for(let j=i+1;j<cells.length;j++){
 let a=cells[i],b=cells[j],diff=W[a.w].filter((v,k)=>v!==W[b.w][k]).length;
 let native=gaps.has((a.u-b.u).toString());
 let e=a.w===b.w||(a.z===b.z&&(S[a.w]===S[b.w]||diff<=2||(diff<=3&&native)))||(a.u===b.u&&diff<=3)||(diff<=1&&native);
 if(e){edges[i].push(j);edges[j].push(i);counts.conflictEdges++;if(a.z!==b.z)counts.crossBaseEdges++;if(a.z!==b.z&&native&&diff<=1)counts.nativeCrossBaseEdges++;if(a.z===b.z&&S[a.w]===S[b.w])counts.equalSumEdges++;}
}
const blocks=[];
for(let block=0;block<2;block++){
 const candidates=new Map();
 for(let cell of cells){let key=String(cell.u);if(candidates.has(key))continue;let list=[];
 // Four candidates, private independent sites; planted equal offsets have real alternatives.
 for(let k=0;k<4;k++){let a=basis(),b=basis(),l=basis(),d=a+l-b-cell.u;assert(d>0n,"positive");let rec=[a,l,b,d];A.push(...rec);list.push(rec);}
 candidates.set(key,list);
 }
 blocks.push(candidates);
}
checkB3(A);
for(let candidates of blocks){
 const used=[],loads=new Map(),recordLoads=new Map();
 for(let i=0;i<cells.length;i++){
  let c=cells[i],list=candidates.get(String(c.u));
  for(let rec of list)assert(rec[0]+rec[1]-rec[2]-rec[3]===c.u,"exact offset");
  let allowed=list.filter(rec=>{let bad=edges[i].some(j=>j<i&&used[j].some(v=>rec.includes(v)));if(bad)counts.rejections++;return !bad;});
  assert(allowed.length>0,"planted assignment");
  let rec=allowed[0];used.push(rec);counts.assigned++;
  let key=rec.map(String).join(",");if(recordLoads.has(key))counts.recordReuse++;recordLoads.set(key,(recordLoads.get(key)||0)+1);
  for(let v of rec){if(loads.has(v))counts.siteReuse++;loads.set(v,(loads.get(v)||0)+1);}
 }
 for(let i=0;i<cells.length;i++)for(let j of edges[i])assert(used[i].every(v=>!used[j].includes(v)),"conflict assignment");
}
counts.plantedCells=cells.length;
assert(counts.crossBaseEdges>0&&counts.equalSumEdges>0&&counts.rejections>0,"positive regression");

    // Separate small genuine donor with nonadjacent cross-base cells at the same offset.
    // All six old roles differ, so reuse is allowed, but explicit load caps still bind.
    const pool2=Array.from({length:6},()=>Array.from({length:3},basis));
    const words2=Array.from({length:3},(_,i)=>pool2.map(p=>p[i]));
    const zCommon=basis(), offsets2=words2.map(w=>zCommon-w.reduce((s,v)=>s+v,0n));
    assert(new Set(offsets2.map(String)).size===3,"distinct bases");
    const A2=pool2.flat(), R2=[];
    for(let i=0;i<3;i++){
      let a=basis(),b=basis(),l=basis(),d=a+l-b-zCommon;
      assert(d>0n,"second donor positive"); R2.push([a,l,b,d]);A2.push(a,l,b,d);
    }
    checkB3(A2);
    counts.recordCapRejections=0;counts.siteCapRejections=0;
    for(let [siteCap,recCap] of [[3,2],[2,3]]){
      let sl=new Map(),rl=Array(R2.length).fill(0);
      for(let w of words2){
        let chosen=-1;
        for(let i=0;i<R2.length;i++){
          if(rl[i]>=recCap){counts.recordCapRejections++;continue;}
          if(R2[i].some(v=>(sl.get(v)||0)>=siteCap)){counts.siteCapRejections++;continue;}
          chosen=i;break;
        }
        assert(chosen>=0,"cap assignment");
        if(rl[chosen])counts.recordReuse++;
        rl[chosen]++;
        for(let v of R2[chosen]){if(sl.has(v))counts.siteReuse++;sl.set(v,(sl.get(v)||0)+1);}
      }
      assert(Math.max(...rl)<=recCap&&Math.max(...sl.values())<=siteCap,"cap bound");
    }
    assert(counts.recordCapRejections>0&&counts.siteCapRejections>0&&counts.recordReuse>0,"positive reuse and saturation");

return counts;
};
console.log(JSON.stringify(main()));
