function rotationTorus(repeat=2){
 function graph(n){
   const vertices=Array.from({length:2+3*(n-1)},(_,i)=>[i]);
   const id=(lane,t)=>!t?0:t===n?1:2+lane*(n-1)+t-1;
   const edges=[];for(let h=0;h<3;h++)for(let t=0;t<n;t++)edges.push([id(h,t),id(h,t+1)].sort((a,b)=>a-b));
   const rot=v=>v<2?v:2+(((v-2)/(n-1)|0)+1)%3*(n-1)+(v-2)%(n-1);
   return {id,rot,face:[...vertices,...edges]};
 }
 const segments=2*(4*repeat+1);
 const source=graph(segments),target=graph(2),ns=source.face.length,nt=target.face.length,cap=ns+nt;
 const word=[0,...Array.from({length:repeat},()=>[1,0,2,0]).flat()];
 function map(v){
   if(v<=1)return v;const lane=(v-2)/(segments-1)|0,t=(v-2)%(segments-1)+1,k=t/2|0;
   if(t%2)return target.id((lane+word[k])%3,1);
   return k%2;
 }
 const P=[...source.face,...target.face,[]],above=Array.from({length:P.length},()=>[]);
 const pIndex=[source,target].map((g,i)=>new Map(g.face.map((f,j)=>[f.join(),(i?ns:0)+j])));
 const rotate=P.map((f,i)=>i===cap?cap:pIndex[+(i>=ns)].get(f.map((i>=ns?target:source).rot).sort((a,b)=>a-b).join()));
 for(let i=0;i<cap;i++){
   const f=P[i];for(let j=0;j<cap;j++)if(i!==j){
     const g=P[j];
     if((i<ns)===(j<ns)&&f.every(x=>g.includes(x)))above[i].push(j);
     else if(i<ns&&j>=ns&&f.every(x=>g.includes(map(x))))above[i].push(j);
   }
   if(i<ns)above[i].push(cap);
 }
 const fiber=[[],[],[]];function add(q){if(q.length>3)throw Error("unexpected fiber dimension");fiber[q.length-1].push(q);for(const z of above[q.at(-1)])add([...q,z]);}
 for(let x=0;x<P.length;x++)add([x]);
 const face=fiber.flat(),N=face.length,idx=new Map(face.map((f,i)=>[f.join(),i]));
 const image=face.map(f=>idx.get(f.map(x=>rotate[x]).join()));
 if(image.some((x,i)=>x===undefined||image[image[x]]!==i))throw Error("fiber rotation");
 const tid=idx.get([cap].join()),h=(j,i)=>j*N+i,p=(j,i)=>(j+3)*N+i,disk=6*N;
 const up=Array.from({length:disk+1},()=>[]);
 for(let y=0;y<N;y++){
   const f=face[y];
   for(let mask=1;mask<1<<f.length;mask++){
     const x=idx.get(f.filter((_,i)=>mask>>i&1).join());
     if(x===undefined)throw Error("incomplete fiber");
     for(let j=0;j<3;j++){
       if(x!==y){up[h(j,x)].push(h(j,y));up[p(j,x)].push(p(j,y));}
       up[h(j,x)].push(p(j,y));up[h((j+1)%3,j===2?image[x]:x)].push(p(j,y));
     }
   }
 }
 for(let j=0;j<3;j++){up[h(j,tid)].push(disk);up[p(j,tid)].push(disk);}
 const levels=[[],[],[],[]];function visit(q){if(q.length>4)throw Error("wrong dimension");levels[q.length-1].push(q);for(const w of up[q.at(-1)])visit([...q,w]);}
 for(let i=0;i<=disk;i++)visit([i]);
 return {levels,disk,fiber:fiber.map(x=>x.length)};
}
function rowStructure(model) {
 const triangle=model.levels[2],tets=model.levels[3],index=new Map(triangle.map((t,i)=>[t.join(),i]));
 const rows=triangle.map(()=>[]);
 tets.forEach((t,j)=>{for(let k=0;k<4;k++) {
   const i=index.get(t.filter((_,h)=>h!==k).join());
   if(i===undefined)throw Error("missing face");
   rows[i].push([j,k%2?-1:1]);
 }});
 const A=tets.map(()=>[]),forest=[];
 for(let i=0;i<rows.length;i++)if(rows[i].length===2) {
   const [[u,x],[v,y]]=rows[i];A[u].push([v,-x*y,i]);A[v].push([u,-x*y,i]);
 }
 const comp=new Int32Array(tets.length).fill(-1),sgn=new Int8Array(tets.length),sizes=[],conflict=new Set();
 for(let i=0;i<tets.length;i++)if(comp[i]<0){
   const id=sizes.length,stack=[i];let size=0;comp[i]=id;sgn[i]=1;
   while(stack.length){
     const v=stack.pop();size++;
     for(const [w,k,r] of A[v])if(comp[w]<0){comp[w]=id;sgn[w]=sgn[v]*k;stack.push(w);forest.push(r);}
       else if(sgn[w]!==sgn[v]*k)conflict.add(r);
   }
   sizes.push(size);
 }
 const red=rows.map(row=>{const h=Array(sizes.length).fill(0);for(const [j,x] of row)h[comp[j]]+=x*sgn[j];return h;});
 const counts={};for(const r of rows)counts[r.length]=(counts[r.length]||0)+1;
 return {rows,comp,sgn,sizes,conflict:[...conflict],red,counts,forest};
}
function certificate(model) {
 const st=rowStructure(model), n=st.sizes.length;
 const singular=st.red.findIndex((r,i)=>st.rows[i].length>2&&Math.abs(r[0])===1&&r.slice(1).every(x=>!x));
 if(singular<0)throw Error("no main-sheet branch");
 const units=Array.from({length:n-1},(_,i)=>st.rows.findIndex(e=>e.length===1&&st.comp[e[0][0]]===i+1));
 if(units.includes(-1))throw Error("missing free auxiliary row");
 return {apex:model.disk,treeRows:st.forest.length,sheets:st.sizes,
    rows:[...st.forest,singular,...units].map(i=>model.levels[2][i])};
}
function independentCheck(m,cert) {
 const rows=cert.rows,n=m.levels[3].length,index=new Map(rows.map((r,i)=>[r.join(),i]));
 if(rows.length!==n||index.size!==n||rows.some(r=>r.includes(cert.apex)))throw Error("bad chart rows");
 const incidence=rows.map(()=>[]);let nz=0;
 for(let j=0;j<n;j++)for(let t=0;t<4;t++){
   const k=index.get(m.levels[3][j].filter((_,i)=>i!==t).join());
   if(k!==undefined){incidence[k].push([j,t%2?-1:1]);nz++;}
 }
 const graph=Array.from({length:n},()=>[]);
 for(let i=0;i<cert.treeRows;i++){
   const r=incidence[i];if(r.length!==2)throw Error("edge degree");
   const [[v,a],[w,b]]=r;graph[v].push([w,-a*b]);graph[w].push([v,-a*b]);
 }
 const comp=new Int32Array(n).fill(-1),orient=new Int8Array(n);let k=0;
 for(let i=0;i<n;i++)if(comp[i]<0){
   const q=[i];comp[i]=k;orient[i]=1;
   for(let j=0;j<q.length;j++)for(const [v,c] of graph[q[j]]){
     const a=c*orient[q[j]];
     if(comp[v]<0){comp[v]=k;orient[v]=a;q.push(v);}
     else if(comp[v]!==k||orient[v]!==a)throw Error("inconsistent edge");
   }
   k++;
 }
 if(k!==n-cert.treeRows)throw Error("not a forest");
 const selected=new Set(),q=incidence.slice(cert.treeRows);
 const coeffs=q.map(r=>{let v=Array(k).fill(0);for(const [j,s] of r)v[comp[j]]+=s*orient[j];return v;});
 for(const row of coeffs){
   const support=row.flatMap((c,i)=>c?[[i,c]]:[]);
   if(support.length!==1||Math.abs(support[0][1])!==1||selected.has(support[0][0]))throw Error("nonunit");
   selected.add(support[0][0]);
 }
 const marked=q[0].map(([j,s])=>s*orient[j]);
 return {order:n,physicalNonzeros:nz,forestEdges:cert.treeRows,components:k,exceptionalRidge:rows[cert.treeRows],markedPositive:marked.filter(x=>x>0).length,markedNegative:marked.filter(x=>x<0).length,absoluteDeterminant:1};
}

const k=Number(process.argv[2]||2);if(!Number.isInteger(k)||k<1)throw Error("positive integer repetition count required");
const model=rotationTorus(k),cert=certificate(model);
if(process.argv.includes("--rows"))console.log(JSON.stringify(cert));
else console.log(JSON.stringify({repeat:k,modulus:3*k+1,fiber:model.fiber,flags:model.levels.map(l=>l.length),apex:model.disk,sheets:cert.sheets,verification:independentCheck(model,cert)}));
