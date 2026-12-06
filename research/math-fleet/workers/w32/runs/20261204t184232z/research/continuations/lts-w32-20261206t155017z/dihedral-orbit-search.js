function orbitExperiment() {
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)};
 const blocksList=[[[5,13,17],[29,37,41]],[[5,13,17,29],[37,41,53,61]],[[5,13,17],[101,109,113]]];
 const points=([x,y])=>Array.from(new Map([[x,y],[x,-y],[-x,y],[-x,-y],[y,x],[y,-x],[-y,x],[-y,-x]].map(p=>[p.join(","),p])).values());
 const results=[];
 for(const blocks of blocksList){
  // Full D4-orbit search: all canonical reps in the radius-64 disk.
  // Four-point orbits also searched in a larger radius-256 disk.
  for(const [R,all] of [[64,true],[256,false]]){
   const ok=Uint8Array.from({length:4*R*R+1},(_,d)=>+(d>0&&blocks.every(B=>B.some(p=>d%p===0))));
   const reps=[];
   for(let x=1;x<=R;x++)for(let y=0;y<=x;y++)if(x*x+y*y<=R*R&&(all||y===0||y===x))reps.push({p:[x,y],pts:points([x,y])});
   const E=reps.map(()=>new Map());let orbitPairs=0,normProbes=0,fullEdges=0;
   for(let i=0;i<reps.length;i++)for(let j=i+1;j<reps.length;j++){
    orbitPairs++;let [x,y]=reps[i].p;let d=new Set(),pass=true;
    for(const [u,v] of reps[j].pts){let t=(x-u)**2+(y-v)**2;normProbes++;if(!ok[t]){pass=false;break}d.add(t)}
    if(pass){let a=[...d].sort((a,b)=>a-b);E[i].set(j,a);E[j].set(i,a);fullEdges++}
   }
   const four=reps.map((r,i)=>r.pts.length===4?i:-1).filter(i=>i>=0),eight=reps.map((r,i)=>r.pts.length===8?i:-1).filter(i=>i>=0);
   let counts={},best={};
   function record(A,B){
    let n=A.reduce((a,i)=>a+reps[i].pts.length,0),D=new Set();
    for(let i of A)for(let j of B){let ds=E[i].get(j);if(!ds)throw Error("bad graph edge");for(let v of ds)D.add(v)}
    let ds=[...D].sort((a,b)=>a-b),g=ds.reduce(gcd,0);let k=String(n);
    let row=counts[k]??(counts[k]={total:0,primitive:0,palettes:{}});row.total++;
    if(g!==1)return;row.primitive++;row.palettes[ds.length]=(row.palettes[ds.length]||0)+1;
    let height=Math.max(...A.concat(B).map(i=>reps[i].p.reduce((s,x)=>s+x*x,0)));
    if(!best[k]||ds.length<best[k].palette.length||(ds.length===best[k].palette.length&&height<best[k].height))best[k]={A:A.map(i=>reps[i].p),B:B.map(i=>reps[i].p),palette:ds,height};
   }
   for(let i=0;i<reps.length;i++)for(let j of E[i].keys())if(i<j&&reps[i].pts.length===reps[j].pts.length)record([i],[j]);
   // Exact all two-vs-two 4-point orbits (unordered color exchange).
   let quadCount=0;
   for(let a=0;a<four.length;a++)for(let b=a+1;b<four.length;b++){
    const i=four[a],j=four[b],N=[...E[i].keys()].filter(k=>E[j].has(k)&&reps[k].pts.length===4).sort((a,b)=>a-b);
    for(let c=0;c<N.length;c++)for(let d=c+1;d<N.length;d++)if(i<N[c]){record([i,j],[N[c],N[d]]);quadCount++}
   }
   // Exact 8-point orbit vs two 4-point orbits.
   for(let i of eight){let N=[...E[i].keys()].filter(k=>reps[k].pts.length===4).sort((a,b)=>a-b);for(let a=0;a<N.length;a++)for(let b=a+1;b<N.length;b++)record([i],[N[a],N[b]])}
   // Independent literal all-pairs recount of each winner: expanded
   // dot product using BigInts, plus oriented modular residue criterion.
   let audits=[];
   for(let [n,w] of Object.entries(best)){
    function expand(reps){let S=new Set();for(let [x,y] of reps)for(let k=0;k<4;k++){for(let [a,b] of [[x,y],[x,-y]])S.add(a+","+b);[x,y]=[-y,x]}return [...S].map(s=>s.split(",").map(BigInt))}
    let A=expand(w.A),B=expand(w.B),D=new Map(),supports=new Set(),pairCount=0;
    if(A.length!==+n||B.length!==+n||A.some(a=>B.some(b=>a[0]===b[0]&&a[1]===b[1])))throw Error("cardinality");
    for(let a of A)for(let b of B){
     let d=a[0]*a[0]+a[1]*a[1]+b[0]*b[0]+b[1]*b[1]-2n*(a[0]*b[0]+a[1]*b[1]);pairCount++;
     let supp=[];
     for(let Bk of blocks){let found=[];for(let p of Bk){let P=BigInt(p),i=0n;while((i*i+1n)%P!==0n)i++;let z=a[0]-b[0],t=a[1]-b[1],hit=(z+i*t)%P===0n||(z-i*t)%P===0n;if(hit!==(d%P===0n))throw Error("split arithmetic mismatch");if(hit)found.push(p)}if(!found.length)throw Error("coverage");supp.push(found.join(","))}
     supports.add(supp.join("|"));D.set(d,(D.get(d)||0)+1);
    }
    let ds=[...D.keys()].map(Number).sort((a,b)=>a-b);
    if(JSON.stringify(ds)!==JSON.stringify(w.palette)||ds.reduce(gcd,0)!==1)throw Error("palette mismatch");
    audits.push({n:+n,pairCount,coordinatesA:A.map(p=>p.map(Number)),coordinatesB:B.map(p=>p.map(Number)),histogram:[...D].map(([d,c])=>[Number(d),c]).sort((a,b)=>a[0]-b[0]),supportPatterns:[...supports].sort()});
   }
   results.push({blocks,R,all,orbits:reps.length,four:four.length,eight:eight.length,orbitPairs,normProbes,fullEdges,quadCount,counts,best,audits});
  }
 }
 return results;
}
console.log(JSON.stringify(orbitExperiment(),null,2));
