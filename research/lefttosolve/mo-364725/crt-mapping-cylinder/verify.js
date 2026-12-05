function moore(d) {
 const V=Array.from({length:3*d},(_,i)=>i+3),cap=3*d+3,facets=[];
 for(let i=0;i<3*d;i++) {
   const j=(i+1)%(3*d),a=i%3,b=j%3;
   facets.push([a,b,V[j]],[a,V[i],V[j]],[cap,V[i],V[j]]);
 }
 const list=[[],[],[]].map(()=>new Map());
 for(const t of facets)for(let m=1;m<8;m++) {
   const f=t.filter((_,i)=>m&(1<<i)).sort((a,b)=>a-b);
   list[f.length-1].set(f.join(","),f);
 }
 return list.flatMap(l=>[...l.values()]);
}
function mappingCylinder(p=3,q=5) {
 if(p<2||q<2)throw Error("degrees must be at least two");
 const degrees=[p*q,p,q],blocks=degrees.map(moore);
 const offsets=[0,blocks[0].length,blocks[0].length+blocks[1].length];
 const objects=blocks.flatMap((s,k)=>s.map((f,j)=>({side:k,face:f,id:j+offsets[k]})));
 const N=objects.length,above=Array.from({length:N},()=>[]);
 const subset=(f,t)=>f.every(x=>t.includes(x));
 function image(v,d){return v<3?v:v===3*p*q+3?3*d+3:3+(v-3)%(3*d);}
 for(const a of objects)for(const b of objects)if(a.id!==b.id) {
    if(a.side===b.side&&subset(a.face,b.face))above[a.id].push(b.id);
    else if(!a.side&&b.side&&subset(a.face.map(v=>image(v,degrees[b.side])),b.face))above[a.id].push(b.id);
 }
 const levels=[[],[],[],[]];
 function walk(t) {
    if(t.length>4)throw Error("dimension exceeds three");
    levels[t.length-1].push(t);
    for(const v of above[t.at(-1)])walk([...t,v]);
 }
 for(let i=0;i<N;i++)walk([i]);
 return {levels,offsets,objects};
}
function rowStructure(model) {
 const triangle=model.levels[2],tets=model.levels[3],index=new Map(triangle.map((t,i)=>[t.join(),i]));
 const rows=triangle.map(()=>[]);
 tets.forEach((t,j)=>{for(let k=0;k<4;k++) {
   const i=index.get(t.filter((_,h)=>h!==k).join());
   if(i===undefined)continue;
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
function apexRows(model,a) {
 const old=model.levels[3],removed=old.filter(t=>t.includes(a)),rem=old.filter(t=>!t.includes(a));
 const taken=new Set(removed.map(t=>t.filter(v=>v!==a).join()));
 const triangles=model.levels[2].filter(f=>!f.includes(a)&&!taken.has(f.join()));
 return {levels:[[],[],triangles,rem],taken,removed};
}
function splitDouble(model,st,tries=500) {
 const {comp,sgn,rows}=st, verts=[...comp].flatMap((v,i)=>v===0?[i]:[]);
 const adj=Array.from({length:comp.length},()=>[]);
 for(let i=0;i<rows.length;i++)if(rows[i].length===2){const [[u],[v]]=rows[i];if(!comp[u]){adj[u].push(v);adj[v].push(u);}}
 let z=787123;function rnd(){z^=z<<13;z^=z>>>17;z^=z<<5;return (z>>>0)/4294967296;}
 for(let j=0;j<tries;j++){
   const left=verts[rnd()*verts.length|0],right=verts[rnd()*verts.length|0];if(left===right)continue;
   const part=new Int8Array(comp.length).fill(-1),queue=[left,right];part[left]=0;part[right]=1;
   for(let k=0;k<queue.length;k++){const u=queue[k];for(const v of adj[u])if(part[v]<0){part[v]=part[u];queue.push(v);}}
   const reduced=rows.map(row=>{const s=[0,0];for(const [v,w] of row)if(!comp[v])s[part[v]]+=w*sgn[v];return s;});
   const vectors=new Map();for(let i=0;i<rows.length;i++)if(reduced[i].some(x=>x)&&rows[i].length!==2)vectors.set(reduced[i].join(),i);
   const candidates=[...vectors.values()];
   for(let x=0;x<candidates.length;x++)for(let y=x+1;y<candidates.length;y++){
     const i=candidates[x],k=candidates[y],[a,b]=reduced[i],[c,d]=reduced[k];
     if(Math.abs(a*d-b*c)===1) {
       const units=st.sizes.slice(1).map((_,j)=>rows.findIndex(e=>e.length===1&&comp[e[0][0]]===j+1));
       if(units.includes(-1))throw Error("missing accessory unit");
       return {j,left,right,i,k,units,reduced:[reduced[i],reduced[k]],parts:[...part].filter(x=>x===0).length};
     }
   }
 }
 return null;
}
function selectPhysical(model,chart,st,split,apex) {
 const {rows,comp}=st,primary=chart.levels[2],graph=chart.levels[3].map(()=>[]);
 for(let i=0;i<rows.length;i++)if(rows[i].length===2){const [[u],[v]]=rows[i];graph[u].push([v,i]);graph[v].push([u,i]);}
 const part=new Int16Array(comp.length).fill(-1),queue=[split.left,split.right];part[split.left]=0;part[split.right]=1;
 for(let k=0;k<queue.length;k++) {const u=queue[k];for(const [v] of graph[u])if(part[v]<0){part[v]=part[u];queue.push(v);}}
 for(let i=0;i<part.length;i++)if(comp[i])part[i]=comp[i]+1;
 const selected=chart.removed.map(t=>t.filter(v=>v!==apex)),seen=new Set();
 const counts=[];
 for(let i=0;i<part.length;i++)if(!seen.has(i)) {
   const q=[i];seen.add(i);let sz=0;
   while(q.length){const v=q.pop();sz++;for(const [w,r] of graph[v])if(!seen.has(w)&&part[v]===part[w]){seen.add(w);q.push(w);selected.push(primary[r]);}}
   counts.push(sz);
 }
 for(const r of [...split.units,split.i,split.k])selected.push(primary[r]);
 if(selected.length!==model.levels[3].length||new Set(selected.map(t=>t.join())).size!==selected.length)throw Error("invalid physical row count");
 if(apex!==null&&selected.some(r=>r.includes(apex)))throw Error("row contains apex");
 return {counts,selected};
}
function smallDet(M) {
 const a=M.map(r=>r.map(BigInt)),n=a.length;if(!n)return 1;
 let den=1n,sign=1n;
 for(let i=0;i<n-1;i++) {
   let k=i;while(k<n&&!a[k][i])k++;if(k===n)return 0;
   if(k!==i){[a[k],a[i]]=[a[i],a[k]];sign=-sign;}
   const pivot=a[i][i];
   for(let l=i+1;l<n;l++)for(let j=i+1;j<n;j++){const t=a[l][j]*pivot-a[l][i]*a[i][j];if(t%den)throw Error("Bareiss division");a[l][j]=t/den;}
   den=pivot;
 }
 const x=a[n-1][n-1]*sign; if(x>9007199254740991n||x< -9007199254740991n)throw Error("oversized determinant");return Number(x);
}
function checkPhysicalD(model,selected) {
 const tops=model.levels[3],rows=selected.map(()=>new Map()),idx=new Map(selected.map((f,i)=>[f.join(),i]));
 for(let j=0;j<tops.length;j++)for(let k=0;k<4;k++) {
   const r=idx.get(tops[j].filter((_,i)=>i!==k).join());
   if(r!==undefined)rows[r].set(j,k%2?-1:1);
 }
  const cols=Array.from({length:tops.length},()=>new Set());
  for(let i=0;i<rows.length;i++)for(const c of rows[i].keys())cols[c].add(i);
  const live=new Set(rows.map((_,i)=>i));
  const liveCols=new Set(cols.map((_,i)=>i));
  let columnPivots=0,rowPivots=0,largest=1;
  function drop(i) {live.delete(i);for(const c of rows[i].keys())cols[c].delete(i);}
  while(live.size>3) {
    let used=false;
    for(const c of liveCols)if(cols[c].size===1) {
      const [i]=cols[c];if(Math.abs(rows[i].get(c))!==1)continue;
      drop(i);liveCols.delete(c);columnPivots++;used=true;break;
    }
    if(used)continue;
    let pivot=null;
    for(const i of live)if(rows[i].size<=2) {
      for(const [c,s] of rows[i])if(Math.abs(s)===1){pivot=[i,c,s];break;}
      if(pivot)break;
    }
    if(!pivot)break;
    const [i,c,s]=pivot,other=[...rows[i]].filter(([d])=>d!==c);
    for(const j of [...cols[c]])if(j!==i) {
      const k=rows[j].get(c)/s;rows[j].delete(c);
      for(const [d,a] of other) {
        const n=(rows[j].get(d)||0)-k*a;
        largest=Math.max(largest,Math.abs(n));
        if(n){rows[j].set(d,n);cols[d].add(j);}else{rows[j].delete(d);cols[d].delete(j);}
      }
    }
    drop(i);liveCols.delete(c);rowPivots++;
  }
  const reduced=[...live].map(i=>[...liveCols].map(j=>rows[i].get(j)||0));
  const det=smallDet(reduced);
  if(Math.abs(det)!==1)throw Error("physical minor not a unit");
  return {checked:tops.length,columnPivots,rowPivots,largest,reducedSize:reduced.length,absoluteDeterminant:Math.abs(det)};
}

const model=mappingCylinder(),apex=110,chart=apexRows(model,apex);
const st=rowStructure(chart),splitting=splitDouble(chart,st,1);
if(!splitting)throw Error("failed recorded graph split");
const selected=selectPhysical(model,chart,st,splitting,apex);
if(process.argv.includes("--rows")) console.log(JSON.stringify(selected.selected));
else console.log(JSON.stringify({faceCounts:model.levels.map(x=>x.length),oldApex:chart.removed.length,chartSheets:st.sizes,parts:selected.counts,split:splitting,exact:checkPhysicalD(model,selected.selected)},null,2));
