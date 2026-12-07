'use strict';

function traceShape(n, lines) {
  const degree = Array(n).fill(0);
  const product = Array.from({length:n}, () => Array(n).fill(-1));
  for (const [a,b,c] of lines) {
    degree[a]++; degree[b]++; degree[c]++;
    product[a][b]=product[b][a]=c;
    product[a][c]=product[c][a]=b;
    product[b][c]=product[c][b]=a;
  }
  let colors=degree.map(String);
  for(let round=0;round<2;round++) {
    const last=colors;
    colors=last.map((v,i)=>v+'<'+lines.filter(t=>t.includes(i)).map(t=>
      t.filter(x=>x!==i).map(x=>last[x]).sort().join(':')).sort().join(',')+'>');
  }
  return {n,lines,degree,product,colors,key:[n,...colors.slice().sort()].join('|')};
}

function isomorphic(x,y) {
  if(x.key!==y.key) return false;
  const p=Array(x.n).fill(-1);
  const options=x.colors.map(v=>y.colors.flatMap((w,j)=>v===w?[j]:[]));
  const order=x.degree.flatMap((d,i)=>d?[i]:[]).sort((i,j)=>options[i].length-options[j].length);
  function assign(k,used) {
    if(k===order.length) return true;
    const i=order[k];
    for(const v of options[i]) if(!(used>>v&1)) {
      let ok=true;
      for(let h=0;h<k;h++) {
        const j=order[h], a=x.product[i][j], b=y.product[v][p[j]];
        if((a<0)!==(b<0) || a>=0 && (x.colors[a]!==y.colors[b] || p[a]>=0 && p[a]!==b)){
          ok=false;break;
        }
      }
      if(!ok) continue;
      p[i]=v;
      if(assign(k+1,used|1<<v)) return true;
      p[i]=-1;
    }
    return false;
  }
  return assign(0,0);
}

function candidateTraces(models,core) {
  const targets=new Map;
  for(const L of models) for(let mask=0;mask<8192;mask++) {
    const U=Array.from({length:13},(_,i)=>i).filter(i=>mask>>i&1);
    const lines=L.filter(t=>t.every(x=>mask>>x&1)).map(t=>t.map(x=>U.indexOf(x)));
    const x=traceShape(U.length,lines);
    if(!targets.has(x.key)) targets.set(x.key,[]);
    const bucket=targets.get(x.key);
    if(!bucket.some(y=>isomorphic(x,y))) bucket.push(x);
  }
  const remaining=Array.from({length:27},()=>new Uint8Array(13));
  for(let i=25;i>=0;i--) {
    remaining[i].set(remaining[i+1]);
    for(const x of core[i]) remaining[i][x]++;
  }
  const degree=new Uint8Array(13), lines=[], accepted=[];
  function enumerate(i) {
    if(lines.length>13) return;
    for(let x=0;x<13;x++) if(degree[x]===2&&!remaining[i][x]) return;
    if(i===26) {
      const triples=Array.from({length:13},(_,v)=>lines.flatMap((j,k)=>core[j].includes(v)?[k]:[]))
        .filter(t=>t.length===3);
      const x=traceShape(lines.length,triples);
      if((targets.get(x.key)||[]).some(y=>isomorphic(x,y)))
        accepted.push(lines.reduce((s,k)=>s|1<<k,0));
      return;
    }
    if(i>0) enumerate(i+1);
    if(core[i].some(x=>degree[x]===3)) return;
    for(const x of core[i]) degree[x]++;
    lines.push(i); enumerate(i+1); lines.pop();
    for(const x of core[i]) degree[x]--;
  }
  enumerate(0);
  return accepted;
}

function geometry(models,which) {
  const core=models[which], masks=candidateTraces(models,core);
  const stars=core[0].slice().sort((a,b)=>a-b).map(x=>core.flatMap((t,i)=>i&&t.includes(x)?[i]:[]));
  const pairs=[], edge=[];
  for(let j=1;j<26;j++) for(let i=1;i<j;i++) pairs.push([i,j]);
  for(let j=0;j<5;j++) for(let i=0;i<j;i++) edge.push([i,j]);
  const factors=[],deg=[0,0,0,0,0],chosen=[];
  function factorsAt(i) {
    if(i===10) { if(deg.every(x=>x===2)) factors.push(chosen.slice());return; }
    const [a,b]=edge[i],cap=2-Math.max(deg[a],deg[b]);
    for(let k=0;k<=cap;k++) {
      deg[a]+=k;deg[b]+=k;chosen.push(k);factorsAt(i+1);
      chosen.pop();deg[a]-=k;deg[b]-=k;
    }
  }
  factorsAt(0);
  const cols=masks.map(mask=>{
    const restrictions=stars.map(star=>{
      const t=star.flatMap((x,i)=>mask>>x&1?[i]:[]);
      if(t.length===0)return -1;
      if(t.length!==2)throw Error('bad star size');
      return edge.findIndex(([a,b])=>a===t[0]&&b===t[1]);
    });
    return {mask,restrictions,coordinates:pairs.flatMap(([a,b],i)=>(mask>>a&1)&&(mask>>b&1)?[i]:[])};
  });
  const pairLocal=pairs.map(([a,b])=>{
    const s=stars.findIndex(t=>t.includes(a)&&t.includes(b));
    if(s<0)return null;
    const i=stars[s].indexOf(a),j=stars[s].indexOf(b);
    return [s,edge.findIndex(([x,y])=>x===i&&y===j)];
  });
  return {stars,pairs,edge,factors,cols,pairLocal};
}

module.exports={geometry};
