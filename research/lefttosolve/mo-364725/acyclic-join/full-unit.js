function combinations(n,k,start=0,m=0,r=[]) {if(!k){r.push(m);return r;}for(let i=start;i<=n-k;i++)combinations(n,k-1,i+1,m|1<<i,r);return r;}
function sides(m) {const a=[];for(let x=m;x;x^=x&-x)a.push(m^(x&-x));return a;}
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
function physicalUnit(A,B) {
  const a=reduceFactor(A,-1), b=reduceFactor(B,0);
  if(a.sizes.length!==1 || b.sizes.join()!=="7,10")throw Error("unexpected regular sheets");
  const physical=[],N=a.tets.length*b.tets.length,nb=b.tets.length,node=(i,j)=>i*nb+j;
  const adj=Array.from({length:N},()=>[]);
  const add=(u,v,row)=>{adj[u].push([v,row]);adj[v].push([u,row]);};
  for(let i=0;i<a.rows.length;i++)if(a.rows[i].length===2) {
    const [[u],[v]]=a.rows[i];
    for(let j=0;j<nb;j++)add(node(u,j),node(v,j),a.ridges[i]|(b.tets[j]<<9));
  }
  for(let j=0;j<b.rows.length;j++)if(b.rows[j].length===2) {
    const [[u],[v]]=b.rows[j];
    for(let i=0;i<a.tets.length;i++)add(node(i,u),node(i,v),a.tets[i]|(b.ridges[j]<<9));
  }
  for(const t of a.tets)for(const z of b.removed)physical.push(t|((z^1)<<9));
  const chartPivots=physical.length, split=node(6,0);
  const part=v=>v===split?0:b.component[v%nb]+1;
  const seen=new Set(),sizes=[];
  for(let v=0;v<N;v++)if(!seen.has(v)) {
    let q=[v],sz=0;seen.add(v);
    while(q.length) {
      const current=q.pop();sz++;
      for(const [w,r] of adj[current])if(!seen.has(w)&&part(w)===part(v)) {
        seen.add(w);q.push(w);physical.push(r);
      }
    }
    sizes.push(sz);
  }
  if(sizes.sort((x,y)=>x-y).join()!=="1,244,350")throw Error("wrong forest partition");
  const extra=[a.ridges[11]|(b.tets[0]<<9),a.tets[6]|(b.ridges[14]<<9),a.tets[0]|(b.ridges[7]<<9)];
  physical.push(...extra);
  const unique=new Set(physical);
  if(unique.size!==1225 || physical.length!==1225 || physical.some(r=>r&(1<<9)))throw Error("invalid chart row list");
  return {apex:9,chartPivots,partSizes:sizes,exceptionalRows:extra,rows:physical};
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
    if(!pivot)throw Error("no elementary pivot");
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
  const [[a,b,c],[d,e,f],[g,h,i]]=reduced;
  const det=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
  if(Math.abs(det)!==1)throw Error("physical minor not a unit");
  return {checked:tops.length,columnPivots,rowPivots,largest,reduced,absoluteDeterminant:Math.abs(det)};
}

const left=[9,63,96,114,47,87,33,10,64,97,115,48,88,34,20,70,100,116,123,125,55,28,76,104,41,84,31,78,29,77,105,42,85,32,79],right=[3,58,92,37,12,5,60,94,39,14,7,61,22,71,26,10,64,25,74,29,16,66,96,112,47,18,68,98,114,49,30,75,101,40,81];
const certificate=physicalUnit(left,right);
if (process.argv.includes("--rows")) console.log(JSON.stringify(certificate));
else console.log(JSON.stringify(checkPhysical(left,right,certificate)));
