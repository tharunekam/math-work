function reflectionTorus() {
 const d=15,b=3*d,rim=i=>i+3,ctr=i=>i+b+3,tip=2*b+3;
 const simplices=[new Map(),new Map(),new Map()];
 function triangle(a,b,c) {
   for(let mask=1;mask<8;mask++){
     const f=[a,b,c].filter((_,i)=>mask>>i&1).sort((x,y)=>x-y);
     simplices[f.length-1].set(f.join(),f);
   }
 }
 for(let i=0;i<b;i++){
   const j=(i+1)%b,strip=[i%3,j%3,rim(j),rim(i)];
   for(let k=0;k<4;k++)triangle(ctr(i),strip[k],strip[(k+1)%4]);
   triangle(tip,rim(i),rim(j));
 }
 const face=simplices.flatMap(m=>[...m.values()].sort((u,v)=>{
   for(let i=0;i<u.length;i++){if(u[i]!==v[i])return u[i]-v[i];}return 0;
 }));
 const m=face.length,tid=face.findIndex(f=>f.length===1&&f[0]===tip);
 const iid=new Map(face.map((s,i)=>[s.join(),i]));
 const neg=(i,k)=>(k-i%k)%k;
 const reversed=v=>v<3?neg(v,3):v<3+b?rim(neg(v-3,b)):v<tip?ctr(neg(v-3-b+1,b)):tip;
 const fImage=face.map(s=>iid.get(s.map(reversed).sort((x,y)=>x-y).join()));
 if(fImage.some((j,i)=>j===undefined||fImage[j]!==i))throw Error("not a cellular involution");
 const h=(j,s)=>j*m+s,p=(j,s)=>(3+j)*m+s,disk=6*m;
 const above=Array.from({length:disk+1},()=>[]);
 for(let x=0;x<m;x++)for(let y=0;y<m;y++)if(face[x].every(v=>face[y].includes(v))){
    for(let j=0;j<3;j++){
      if(x!==y){above[h(j,x)].push(h(j,y));above[p(j,x)].push(p(j,y));}
      above[h(j,x)].push(p(j,y));
      above[h((j+1)%3,j===2?fImage[x]:x)].push(p(j,y));
    }
 }
 for(let j=0;j<3;j++){above[h(j,tid)].push(disk);above[p(j,tid)].push(disk);}
 for(const row of above){row.sort((a,b)=>a-b);if(row.length!==new Set(row).size)throw Error("duplicate comparison");}
 const levels=[[],[],[],[]];
 function walk(t){if(t.length>4)throw Error("wrong dimension");levels[t.length-1].push(t);for(const w of above[t.at(-1)])walk([...t,w]);}
 for(let v=0;v<=disk;v++)walk([v]);
 if(levels[3].some(f=>f.includes(disk)))throw Error("disk should be outside all top facets");
 return {levels,disk,tip,faceCounts:simplices.map(f=>f.size)};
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
function chooseRows(model) {
 const st=rowStructure(model);
 if(st.sizes.length!==1)throw Error("multiple unsigned components");
 const extra=st.red.findIndex((v,i)=>st.rows[i].length===15&&Math.abs(v[0])===1);
 if(extra<0)throw Error("no exact unit branch");
 return {apex:model.disk,extra:selectedFace(extra),rows:[...st.forest,extra].map(selectedFace)};
 function selectedFace(i){return model.levels[2][i];}
}
function recheck(model,rows,apex) {
 const n=model.levels[3].length;
 if(rows.length!==n||rows.some(r=>r.includes(apex)))throw Error("wrong physical chart");
 const index=new Map(rows.map((r,i)=>[r.join(),i]));
 if(index.size!==n)throw Error("duplicate physical row");
 const physical=rows.map(()=>[]);let incidences=0;
 for(let j=0;j<n;j++){
   const cell=model.levels[3][j];
   for(let k=0;k<4;k++) {
     const r=cell.filter((_,i)=>i!==k).join();
     if(index.has(r)){physical[index.get(r)].push([j,k%2?-1:1]);incidences++;}
   }
 }
 const adjacency=Array.from({length:n},()=>[]);
 for(let i=0;i<n-1;i++){
   const r=physical[i];if(r.length!==2)throw Error("not a signed edge");
   const [[v,a],[w,b]]=r;adjacency[v].push([w,-a*b]);adjacency[w].push([v,-a*b]);
 }
 const sign=new Int8Array(n),q=[0];sign[0]=1;
 for(let i=0;i<q.length;i++)for(const [w,s] of adjacency[q[i]]){
    const val=sign[q[i]]*s;
    if(sign[w]&&sign[w]!==val)throw Error("inconsistent forest");
    if(!sign[w]){sign[w]=val;q.push(w);}
 }
 if(q.length!==n)throw Error("forest disconnected");
 const terms=physical.at(-1).map(([j,s])=>s*sign[j]),value=terms.reduce((a,b)=>a+b,0);
 if(terms.length!==15||Math.abs(value)!==1)throw Error("singular row did not give a unit");
 return {order:n,physicalNonzeros:incidences,verifiedSignedTreeEdges:n-1,exceptionalRidge:rows.at(-1),positive:terms.filter(x=>x>0).length,negative:terms.filter(x=>x<0).length,absoluteDeterminant:1};
}

const model=reflectionTorus();
const certificate=chooseRows(model);
if(process.argv.includes("--rows"))console.log(JSON.stringify(certificate));
else console.log(JSON.stringify({fiber:model.faceCounts,flags:model.levels.map(l=>l.length),apex:certificate.apex,verification:recheck(model,certificate.rows,certificate.apex)}));
