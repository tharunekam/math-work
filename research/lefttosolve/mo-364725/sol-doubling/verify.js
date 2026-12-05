function solMesh(){
 const period=36,mod=x=>(x%period+period)%period,middle=(vs)=>vs[0].map((_,j)=>{const v=vs.reduce((x,a)=>x+a[j],0)/vs.length;if(!Number.isInteger(v))throw Error("nonintegral center");return v;});
 const lift=(v,t,s)=>[v[0],v[1],t,s],mid=(a,b)=>middle([a,b]);
 const cone=(v,faces)=>faces.map(f=>[v,...f]);
 function square(x,y,w){return [[x,y],[x+w,y],[x+w,y+w],[x,y+w]];}
 const edges=q=>q.map((x,i)=>[x,q[(i+1)%q.length]]);
 function diag(q,t){return t===period?[[q[0],q[1],q[3]],[q[1],q[2],q[3]]]:[[q[0],q[1],q[2]],[q[0],q[2],q[3]]];}
 function rect(a,b,c,d,refine=false){
   const z=middle([a,b,c,d]),ring=refine?[a,b,c,mid(c,d),d]:[a,b,c,d];
   return cone(z,edges(ring));
 }
 function sideTs(a,t,s){
   return rect(lift(a,t,s),lift(a,t+12,s),lift(a,t+12,s+12),lift(a,t,s+12));
 }
 function sideT(e,t,s){
   const [a,b]=e;
   return rect(lift(a,t,s),lift(b,t,s),lift(b,t+12,s),lift(a,t+12,s));
 }
 function sideS(e,t,s){
   const [a,b]=e;
   return rect(lift(a,t,s),lift(b,t,s),lift(b,t,s+12),lift(a,t,s+12),s===24);
 }
 function sSlice(q,t,s){
   const end=(u)=>diag(q,u).map(f=>f.map(v=>lift(v,u,s)));
   const boundary=[...end(t),...end(t+12),...edges(q).flatMap(e=>sideT(e,t,s))];
   return cone(lift(middle(q),t+6,s),boundary);
 }
 function faceT(tr,t,s){
   const [a,b,c]=tr,ab=mid(a,b),bc=mid(b,c),ac=mid(a,c);
   const upper=s===24?[[a,ab,ac],[b,bc,ab],[c,ac,bc],[ab,bc,ac]]:[tr];
   const boundary=[tr.map(x=>lift(x,t,s)),...upper.map(f=>f.map(x=>lift(x,t,s+12))),...edges(tr).flatMap(e=>sideS(e,t,s))];
   return cone(lift(middle(tr),t,s+6),boundary);
 }
 function sideXY(e,t,s){
   const [a,b]=e,m=mid(a,b),upper=s===24?[[a,m],[m,b]]:[e];
   const bd=[...sideT(e,t,s),...upper.flatMap(u=>sideT(u,t,s+12)),...sideS(e,t,s),...sideS(e,t+12,s),...sideTs(a,t,s),...sideTs(b,t,s)];
   return cone(lift(m,t+6,s+6),bd);
 }
 function label(v){
   let [x,y,t,s]=v;
   if(t===period){[x,y]=[x+y,x];t=0;}
   if(s===period){x*=2;y*=2;s=0;}
   return ((mod(x)*period+mod(y))*period+t)*period+s;
 }
function openSimplexKey(corners){
 const maxT=corners.every(v=>v[2]===period),maxS=corners.every(v=>v[3]===period);
 const cp=corners.map(v=>{let [x,y,t,s]=v;if(maxT){[x,y]=[x+y,x];t=0;}if(maxS){x*=2;y*=2;s=0;}return [x,y,t,s];});
 const dx=period*Math.floor(Math.min(...cp.map(v=>v[0]))/period);
 const dy=period*Math.floor(Math.min(...cp.map(v=>v[1]))/period);
 return cp.map(([x,y,t,s])=>[x-dx,y-dy,t,s].join(".")).sort().join("/");
}
 const actualFaces=Array.from({length:5},()=>new Map());
 const tops=[],keys=new Set(),vertexSet=new Set();
 for(let x=0;x<period;x+=12)for(let y=0;y<period;y+=12)
 for(let t=0;t<period;t+=12)for(let s=0;s<period;s+=12){
   const q=square(x,y,12),fine=s===24?[square(x,y,6),square(x+6,y,6),square(x,y+6,6),square(x+6,y+6,6)]:[q];
   const bd=[...sSlice(q,t,s),...fine.flatMap(q0=>sSlice(q0,t,s+12)),...diag(q,t).flatMap(z=>faceT(z,t,s)),...diag(q,t+12).flatMap(z=>faceT(z,t+12,s)),...edges(q).flatMap(e=>sideXY(e,t,s))];
   const center=lift(middle(q),t+6,s+6);
   for(const f of cone(center,bd)){
     const w=f.map(label);
     for(let mask=1;mask<32;mask++){
       const corners=f.filter((_,j)=>mask>>j&1);
       const k=w.filter((_,j)=>mask>>j&1).sort((a,b)=>a-b).join();
       const newKey=openSimplexKey(corners), old=actualFaces[corners.length-1].get(k);
       if(old!==undefined&&old!==newKey)throw Error("distinct open simplices have the same physical vertices: "+k+" / "+old+" / "+newKey);
       actualFaces[corners.length-1].set(k,newKey);
     }
     const v=w.sort((a,b)=>a-b);
     if(v.some((w,i)=>i&&w===v[i-1]))throw Error("degenerate quotient simplex");
     const k=v.join();if(keys.has(k))throw Error("repeated quotient simplex");
     keys.add(k);tops.push(v);for(const z of v)vertexSet.add(z);
   }
 }
 const rowMap=new Map();
 for(let j=0;j<tops.length;j++)for(let k=0;k<5;k++){
    const r=tops[j].filter((_,i)=>i!==k),key=r.join();
    if(!rowMap.has(key))rowMap.set(key,{r,inc:[]});
    rowMap.get(key).inc.push([j,k%2?-1:1]);
 }
 const rows=[...rowMap.values()].sort((u,v)=>{for(let i=0;i<4;i++)if(u.r[i]!==v.r[i])return u.r[i]-v.r[i];return 0;});
 const geometries=[...vertexSet].sort((x,y)=>x-y);
 return {tops,rows,geometries,fVector:actualFaces.map(a=>a.size)};
}
function discoverSol(model,seed=0){
 const {tops,rows}=model,adj=tops.map(()=>[]);
 for(let i=0;i<rows.length;i++) {
   const e=rows[i].inc;
   if(e.length!==2&&e.length!==5)throw Error("incompatible seam");
   if(e.length===2){const [[a,x],[b,y]]=e;adj[a].push([b,-x*y,i]);adj[b].push([a,-x*y,i]);}
 }
 let u=seed>>>0;function random(){u^=u<<13;u^=u>>>17;u^=u<<5;return u>>>0;}
 if(seed)for(const list of adj)for(let h=list.length-1;h>0;h--){const j=random()%(h+1);[list[h],list[j]]=[list[j],list[h]];}
 const sign=new Int8Array(tops.length),q=[0],forest=[],unbalanced=new Set();sign[0]=1;
 while(q.length){const i=q.pop();for(const [j,c,r] of adj[i]){
   if(!sign[j]){sign[j]=sign[i]*c;q.push(j);forest.push(r);}
   else if(sign[j]!==sign[i]*c)unbalanced.add(r);
 }}
 if(forest.length!==tops.length-1)throw Error("multiple sheet components");
 const singular=rows.findIndex(({inc})=>inc.length===5&&Math.abs(inc.reduce((a,[j,c])=>a+c*sign[j],0))===1);
 if(singular<0)return null;
 const terms=rows[singular].inc.map(([j,c])=>sign[j]*c);
 return {seed,conflicts:unbalanced.size,branch:rows[singular].r,signs:terms,rows:[...forest,singular].map(i=>rows[i].r)};
}
function physicalSolCheck(model,cert) {
 const n=model.tops.length,ix=new Map(cert.rows.map((r,i)=>[r.join(),i]));
 if(ix.size!==n)throw Error("incorrect number of physical rows");
 const data=cert.rows.map(()=>[]);
 let nonzeros=0;
 for(let j=0;j<n;j++)for(let k=0;k<5;k++){
   const id=ix.get(model.tops[j].filter((_,i)=>i!==k).join());
   if(id!==undefined){data[id].push([j,k%2?-1:1]);nonzeros++;}
 }
 const adj=data.map(()=>[]);
 for(let i=0;i<n-1;i++){
   const e=data[i];if(e.length!==2)throw Error("forest row is not an actual binary incidence");
   const [[a,s],[b,t]]=e;adj[a].push([b,-s*t]);adj[b].push([a,-s*t]);
 }
 const ori=new Int8Array(n),bfs=[0];ori[0]=1;
 for(let i=0;i<bfs.length;i++)for(const [w,s] of adj[bfs[i]]){
   const expect=ori[bfs[i]]*s;
   if(!ori[w]){bfs.push(w);ori[w]=expect;}else if(ori[w]!==expect)throw Error("not an oriented forest");
 }
 if(bfs.length!==n)throw Error("selected tree is disconnected");
 const terms=data.at(-1).map(([j,s])=>s*ori[j]);
 if(terms.length!==5||Math.abs(terms.reduce((a,b)=>a+b))!==1)throw Error("nonunit");
 return {order:n,physicalNonzeros:nonzeros,forestEdges:n-1,exceptionalRidge:cert.rows.at(-1),positives:terms.filter(v=>v>0).length,negatives:terms.filter(v=>v<0).length,absoluteDeterminant:1};
}

const model=solMesh(),cert=discoverSol(model,0);
if(!cert)throw Error("no physical unit");
if(process.argv.includes("--rows"))console.log(JSON.stringify(cert));
else {const degrees={};for(const z of model.rows)degrees[z.inc.length]=(degrees[z.inc.length]||0)+1;
console.log(JSON.stringify({f:model.fVector,degrees,seed:cert.seed,physical:physicalSolCheck(model,cert)}));}
