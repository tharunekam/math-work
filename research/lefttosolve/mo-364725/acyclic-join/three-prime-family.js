function combinations(n,k,start=0,m=0,r=[]) {if(!k){r.push(m);return r;}for(let i=start;i<=n-k;i++)combinations(n,k-1,i+1,m|1<<i,r);return r;}
function sides(m) {const a=[];for(let x=m;x;x^=x&-x)a.push(m^(x&-x));return a;}
function closure(top) {const levels=[top];while(levels[0][0])levels.unshift([...new Set(levels[0].flatMap(sides))].sort((a,b)=>a-b));return levels;}
function smith(columnFaces,rowFaces) {
 const idx=new Map(rowFaces.map((r,i)=>[r,i]));
 const m=rowFaces.length,n=columnFaces.length;
 const a=Array.from({length:m},()=>Array(n).fill(0n));
 for(let j=0;j<n;j++)for(const [s,i] of sides(columnFaces[j]).map((x,i)=>[x,i]))a[idx.get(s)][j]=i%2?-1n:1n;
 const factors=[];
 for(let k=0;k<Math.min(m,n);k++) {
   let found=null;
   for(let i=k;i<m&&!found;i++)for(let j=k;j<n;j++)if(a[i][j]){found=[i,j];break;}
   if(!found)break;
   const swapRow=(u,v)=>{[a[u],a[v]]=[a[v],a[u]];};
   const swapCol=(u,v)=>{for(let i=0;i<m;i++)[a[i][u],a[i][v]]=[a[i][v],a[i][u]];};
   swapRow(k,found[0]);swapCol(k,found[1]);
   while(true) {
     let restart=false;
     for(let i=k+1;i<m;i++)if(a[i][k]) {
       const q=a[i][k]/a[k][k];
       for(let j=k;j<n;j++)a[i][j]-=q*a[k][j];
       if(a[i][k]){swapRow(k,i);restart=true;break;}
     }
     if(restart)continue;
     for(let j=k+1;j<n;j++)if(a[k][j]) {
       const q=a[k][j]/a[k][k];
       for(let i=k;i<m;i++)a[i][j]-=q*a[i][k];
       if(a[k][j]){swapCol(k,j);restart=true;break;}
     }
     if(restart)continue;
     for(let i=k+1;i<m&&!restart;i++)for(let j=k+1;j<n;j++)if(a[i][j]%a[k][k]){
       for(let h=k;h<n;h++)a[k][h]+=a[i][h];restart=true;break;
     }
     if(!restart)break;
   }
   const value=a[k][k]<0n?-a[k][k]:a[k][k];if(factors.length&&value%factors.at(-1))throw Error("divisibility failure");factors.push(value);
 }
 return {rank:factors.length,nonunit:factors.filter(x=>x>1n).map(String)};
}
function reduceFactor(seed,apex) {
  const T=combinations(9,4),k=apex<0?0:1<<apex,faces=seed.map(i=>T[i]);
  const removed=faces.filter(x=>x&k),fixed=new Set(removed.map(t=>t^k)),tets=faces.filter(t=>!(t&k));
  const ridges=combinations(9,3).filter(r=>!(r&k)&&!fixed.has(r));
  const rows=ridges.map(r=>tets.flatMap((t,j)=>{const i=sides(t).indexOf(r);return i<0?[]:[[j,i%2?-1:1]];}));
  const N=tets.length, adj=Array.from({length:N},()=>[]), total=rows.length;
  for(let i=0;i<rows.length;i++)if(rows[i].length===2) {const [[p,a],[q,b]]=rows[i];adj[p].push([q,-a*b,i]);adj[q].push([p,-a*b,i]);}
  const seen=new Int8Array(N),component=new Int16Array(N),forest=[], conflicts=[], sizes=[];
  for(let j=0;j<N;j++)if(!seen[j]){let stack=[j],id=sizes.length,ns=0;seen[j]=1;component[j]=id;
    while(stack.length){const v=stack.pop();ns++;for(const [w,sign,i] of adj[v]){if(!seen[w]){seen[w]=seen[v]*sign;component[w]=id;stack.push(w);forest.push(i);}else if(seen[w]!==seen[v]*sign)conflicts.push(i);}}
    sizes.push(ns);
  }
  const reduced=rows.map((r,i)=>{let m=Array(sizes.length).fill(0);for(const [p,c] of r)m[component[p]]+=seen[p]*c;return m;});
  return {apex,removed,tets,ridges,rows,forest,sizes,conflicts:[...new Set(conflicts)],reduced,orient:[...seen],component:[...component]};
}
function productCertificate(sa,sb,apex,plan) {
 const a=reduceFactor(sa,apex),b=reduceFactor(sb,-1),nb=b.tets.length,n=a.tets.length*nb;
 const physical=[];
 for(const t of a.removed)for(const s of b.tets)physical.push((t^(1<<apex))|(s<<9));
 const graph=Array.from({length:n},()=>[]),key=(i,j)=>i*nb+j;
 const edge=(u,v,r)=>{graph[u].push([v,r]);graph[v].push([u,r]);};
 for(let r=0;r<a.rows.length;r++)if(a.rows[r].length===2) {
   const [[i],[h]]=a.rows[r];
   for(let j=0;j<nb;j++)edge(key(i,j),key(h,j),a.ridges[r]|(b.tets[j]<<9));
 }
 for(let r=0;r<b.rows.length;r++)if(b.rows[r].length===2) {
   const [[j],[k]]=b.rows[r];
   for(let i=0;i<a.tets.length;i++)edge(key(i,j),key(i,k),a.tets[i]|(b.ridges[r]<<9));
 }
 const parted=typeof plan.u==="number";
 const special=parted?key(plan.u,plan.v):-1;
 const part=node=>node===special?-1:a.component[node/nb|0]*b.sizes.length+b.component[node%nb];
 const seen=new Set(),parts=[];
 for(let i=0;i<n;i++)if(!seen.has(i)) {
   const q=[i];let sz=0;seen.add(i);
   while(q.length) {const v=q.pop();sz++;for(const [w,r] of graph[v])if(!seen.has(w)&&part(w)===part(i)){seen.add(w);q.push(w);physical.push(r);}}
   parts.push(sz);
 }
 if(parts.length!==a.sizes.length*b.sizes.length+(parted?1:0))throw Error("disconnected part or lost split");
 for(let d=0;d<plan.rows.length;d++) {
   const [tag,r,sheet]=plan.rows[d],f=tag==="a"?a:b,other=tag==="a"?b:a,mark=tag==="a"?plan.u:plan.v,at=tag==="a"?plan.v:plan.u;
   let picked=false;
   for(let j=0;j<other.tets.length;j++)if(other.component[j]===sheet) {
     const x=parted&&j===at?f.rows[r].find(([i])=>i===mark):null;
     const c=x?x[1]*f.orient[mark]:0;
     if(parted&&c!==plan.first[d])continue;
     physical.push(tag==="a"?f.ridges[r]|(other.tets[j]<<9):other.tets[j]|(f.ridges[r]<<9));picked=true;break;
   }
   if(!picked)throw Error("unrealizable slice");
 }
 if(new Set(physical).size!==sa.length*sb.length||physical.some(x=>x&1<<apex))throw Error("invalid physical selection");
 return {apex,size:sa.length*sb.length,parts,rows:physical};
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
function checkPhysical(A,B,cert) {
  const tc=combinations(9,4),tops=A.flatMap(i=>B.map(j=>tc[i]|(tc[j]<<9)));
  const rows=cert.rows.map(()=>new Map()),idx=new Map(cert.rows.map((r,i)=>[r,i]));
  for(let j=0;j<tops.length;j++) {
    let sign=1;
    for(let v=0;v<18;v++)if(tops[j]&(1<<v)) {
      const r=tops[j]^(1<<v);
      if(idx.has(r))rows[idx.get(r)].set(j,sign);
      sign=-sign;
    }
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

const seeds={"3":[9,63,96,114,47,87,33,10,64,97,115,48,88,34,20,70,100,116,123,125,55,28,76,104,41,84,31,78,29,77,105,42,85,32,79],"5":[3,58,92,37,12,5,60,94,39,14,7,61,22,71,26,10,64,25,74,29,16,66,96,112,47,18,68,98,114,49,30,75,101,40,81],"43":[0,56,91,111,46,15,3,2,58,21,71,101,40,12,10,64,97,115,48,88,34,14,67,99,39,83,108,44,16,68,24,73,102,117,49,20,70,100,116,123,125,55,28,76,104,41,84,31,78,35,80,106,119,124,54,90]};
const plans=[{"u":6,"v":6,"rows":[["a",2,0],["a",3,0],["a",6,0],["a",9,0],["a",10,0],["a",14,0],["a",15,0],["a",19,0],["a",21,0],["a",26,0],["a",29,0],["a",31,0],["b",11,0]],"first":[1,0,0,0,0,0,0,0,0,0,0,0,1]},{"rows":[["a",0,0],["b",4,6],["a",3,0],["a",22,0],["a",9,1],["b",4,0],["b",9,11],["a",15,1],["b",4,7],["a",10,1],["a",11,0],["a",9,0],["b",9,1],["a",22,1],["a",17,0],["a",17,1],["a",18,0],["a",27,0],["a",23,0],["b",4,8],["a",7,0],["b",9,10],["a",24,1],["b",4,13],["a",26,0],["a",26,1],["a",7,1],["a",27,1]]}];
const result={};
const factor=closure(seeds[43].map(i=>combinations(9,4)[i]));
result.counts=factor.map(f=>f.length);
result.smith=factor.map((f,i)=>i?smith(f,factor[i-1]):null);
for(const [j,p,apex] of [[0,3,0],[1,5,7]]) {
  const c=productCertificate(seeds[43],seeds[p],apex,plans[j]);
  if(process.argv.includes("--rows-"+p)) console.log(JSON.stringify(c));
  result["join"+p]=checkPhysical(seeds[43],seeds[p],c);
}
if(!process.argv.some(s=>s.startsWith("--rows-")))console.log(JSON.stringify(result));
