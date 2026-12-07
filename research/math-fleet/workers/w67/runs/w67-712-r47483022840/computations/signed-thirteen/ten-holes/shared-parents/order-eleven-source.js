function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function tables(n){
  const pairs=[],full=(1<<n)-1;
  for(let m=0;m<=full;m++)if(pop(m)===2)pairs.push(m);
  const low=new Int32Array(full+1),high=new Int32Array(full+1);
  for(let mask=0;mask<=full;mask++)for(let i=0;i<pairs.length;i++)if((mask&pairs[i])===pairs[i]){
    if(i<26)low[mask]|=1<<i;else high[mask]|=1<<(i-26);
  }
  const byLow=Array.from({length:n},(_,i)=>low[full]^low[full^(1<<i)]);
  const byHigh=Array.from({length:n},(_,i)=>high[full]^high[full^(1<<i)]);
  return {n,pairs,full,low,high,byLow,byHigh,allLow:low[full],allHigh:high[full],count:sizes(n)};
}
function canonicalDirectedH(rows,holes){
  const n=rows.length,H=Array.from({length:n},(_,i)=>holes.filter(t=>t&(1<<i)).length), hp=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>holes.filter(t=>(t&(1<<i))&&(t&(1<<j))).length));
  let labels=rows.map((m,i)=>[pop(m),rows.filter(r=>r&(1<<i)).length,H[i]].join(","));
  function rank(s){const keys=[...new Set(s)].sort();const r=new Map(keys.map((x,i)=>[x,i]));return s.map(x=>r.get(x));}
  let colors=rank(labels);
  while(true){
    const next=rank(colors.map((c,i)=>[c,...colors.map((d,j)=>d+"/"+(i===j?3:(rows[i]>>j&1)?1:(rows[j]>>i&1)?2:0)+"/"+hp[i][j]).sort()].join("|")));
    const same=next.every((c,i)=>next.every((d,j)=>(c===d)===(colors[i]===colors[j])));
    colors=next;if(same)break;
  }
  const groups=Array.from({length:Math.max(...colors)+1},(_,c)=>colors.map((x,i)=>x===c?i:-1).filter(i=>i>=0));
  const order=[],map=Array(n);let best=null;
  function emit(){
    order.forEach((u,i)=>map[u]=i);
    const r=order.map(u=>vertices(rows[u]).reduce((a,v)=>a|(1<<map[v]),0));
    const t=holes.map(m=>vertices(m).reduce((a,v)=>a|(1<<map[v]),0)).sort((a,b)=>a-b);
    const z=String.fromCharCode(...r,...t);if(best===null||z<best)best=z;
  }
  function visit(g){if(g===groups.length){emit();return;}
    const q=groups[g];
    function choose(left){if(!left.length){visit(g+1);return;}
      for(const u of left){order.push(u);choose(left.filter(x=>x!==u));order.pop();}}
    choose(q);
  }visit(0);
  const packed=Array.from(best,c=>c.charCodeAt(0));return {key:best,rows:packed.slice(0,n),holes:packed.slice(n)};
}
function ordinaryFromRows(rows,holes){
  const n=rows.length,hs=new Set(holes),old=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    const t=1<<i|1<<j|1<<k;
    if(!hs.has(t)&&[i,j,k].every(v=>(rows[v]&(t^(1<<v)))!==(t^(1<<v))))old.push(t);
  }return old;
}




function canonOrd(n,edges){
 const tr=edges.map(vertices),pc=Array.from({length:n},()=>new Uint8Array(n)),degree=Array(n).fill(0),set=new Set(edges);
 for(const t of tr)for(const i of t){degree[i]++;for(const j of t)if(j!==i)pc[i][j]++;}
 const twins=Array.from({length:n},()=>Array(n).fill(false));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(degree[i]===degree[j]){
  const m=(1<<i)|(1<<j);twins[i][j]=twins[j][i]=edges.every(t=>!(t&(1<<i))||(t&(1<<j))||set.has(t^m));
 }
 function rank(a){const levels=Array.from(new Set(a)).sort(),map=new Map(levels.map((s,i)=>[s,i]));return a.map(s=>map.get(s));}
 let best=null,bestEdges=null;
 function search(colors){
  for(;;){
   const ts=Array.from({length:n},()=>[]);
   for(const t of tr)for(const i of t){const other=t.filter(x=>x!==i).map(x=>colors[x]);ts[i].push(Math.min(...other)*n+Math.max(...other));}
   const labels=colors.map((v,i)=>[v,pc[i].map((d,j)=>n*colors[j]+d).sort().join('.'),ts[i].sort((a,b)=>a-b).join('.')].join('|'));
   const next=rank(labels);if(new Set(next).size===new Set(colors).size){colors=next;break;}colors=next;
  }
  const groups=Array.from({length:Math.max(...colors)+1},(_,c)=>Array.from({length:n},(_,i)=>i).filter(i=>colors[i]===c));
  let branch=null;for(const g of groups)if(g.length>1&&!g.every(j=>j===g[0]||twins[g[0]][j])&&(!branch||g.length<branch.length))branch=g;
  if(branch){const prev=[];for(const j of branch)if(!prev.some(k=>twins[k][j])){prev.push(j);const next=colors.slice();next[j]=n;search(next);}return;}
  const order=groups.flat(),ren=Array(n);order.forEach((v,j)=>ren[v]=1<<j);
  const arr=tr.map(t=>ren[t[0]]|ren[t[1]]|ren[t[2]]).sort((a,b)=>a-b),key=String.fromCharCode(...arr);
  if(best===null||key<best){best=key;bestEdges=arr;}
 }
 search(rank(degree));return {key:best,holes:bestEdges};
}

function ordinaryLayer(parents,target) {
 const n=parents[0].n,pairs=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs.push((1<<i)|(1<<j));
 const P=pairs.length,ends=pairs.map(vertices),index=new Map(pairs.map((v,i)=>[v,i]));
 const keep=new Map();let nodes=0,labels=0;
 for(const par of parents){
   const ord=par.edges,e=ord.length,added=target-e,k=P-added;if(k<0||k>P||added<0)continue;
   const deg=Array(n).fill(0);for(const m of ord)for(const j of vertices(m))deg[j]++;
   const budget=deg.map(v=>v+n-1-added);if(budget.some(d=>d<0))continue;
   const tri=ord.map(m=>vertices(m).map(i=>index.get(m^(1<<i))));
   const state=new Int8Array(P),spent=Array(n).fill(0);
   function can(p){return !state[p]&&ends[p].every(i=>spent[i]<budget[i]);}
   function set(p,v){state[p]=v;if(v<0)for(const i of ends[p])spent[i]++;}
   function undo(p){if(state[p]<0)for(const i of ends[p])spent[i]--;state[p]=0;}
   function record(){
     labels++;const edges=ord.concat(pairs.filter((_,i)=>state[i]>=0).map(m=>m|(1<<n)));
     const r=canonOrd(n+1,edges);if(!keep.has(r.key))keep.set(r.key,{n:n+1,edges:r.holes});
   }
   function fill(start,left){
     if(!left){record();return;}
     for(let j=start;j<=P-left;j++)if(can(j)){set(j,-1);fill(j+1,left-1);undo(j);}
   }
   function walk(left){
      nodes++;if(left<0)return;
      let branch=null,disjoint=0;const allocated=new Uint8Array(P);
      for(const tr of tri){
        if(tr.some(p=>state[p]<0))continue;const options=tr.filter(can);
        if(!options.length)return;
        if(!branch||options.length<branch.length)branch=options;
        if(options.every(p=>!allocated[p])){disjoint++;for(const p of options)allocated[p]=1;if(disjoint>left)return;}
      }
      if(!branch){fill(0,left);return;}
      for(const p of branch){
        set(p,-1);walk(left-1);undo(p);set(p,1);
      }for(const p of branch)undo(p);
   }
   walk(k);
 }
 return {parents:parents.length,nodes,labels,roster:Array.from(keep.values())};
}
function conflictRows(n,ordinary,h,record){
  const full=(1<<n)-1, required=n*(n-1)*(n-2)/6-ordinary.length-h;
  const base=[],allowed=[],forced=[],selected=[],weights=[];
  for(let u=0;u<n;u++){
    let options=[],clashes=ordinary.filter(t=>t&(1<<u)).map(t=>t^(1<<u));
    for(let mask=0;mask<=full;mask++)if(!(mask&(1<<u))&&clashes.every(p=>(p&mask)!==p)){
      const d=pop(mask);options.push([mask,d*(d-1)/2]);
    }
    options.sort((a,b)=>b[1]-a[1]);base.push(options);allowed[u]=full^(1<<u);forced[u]=0;
  }
  let nodes=0,assignments=0;
  function visit(){
    nodes++;let cap=0;const opt=[],cost=[];
    for(let u=0;u<n;u++){
      const q=base[u].filter(([m])=>!(m&~allowed[u])&&(m&forced[u])===forced[u]);
      if(!q.length)return;opt[u]=q;selected[u]=q[0][0];weights[u]=q[0][1];cap+=weights[u];
      cost[u]=[];
      for(let b=selected[u];b;b&=b-1){
        const bit=b&-b,v=31-Math.clz32(bit),other=q.find(([m])=>!(m&bit));
        cost[u][v]=other?weights[u]-other[1]:1000;
      }
    }
    if(cap<required)return;
    let best=-1,p=-1,q=-1;
    const conflicts=[];
    for(let u=0;u<n;u++)for(let v=0;v<u;v++)if((selected[u]&(1<<v))&&(selected[v]&(1<<u))){
      let a=cost[u][v],b=cost[v][u];conflicts.push([Math.min(a,b),u,v]);
      let score=256*Math.min(a,b)+Math.max(a,b);
      if(score>best){best=score;p=a>=b?u:v;q=a>=b?v:u;}
    }
    if(p>=0){
      let used=0,loss=0;conflicts.sort((a,b)=>b[0]-a[0]);
      for(const [d,u,v] of conflicts){const both=(1<<u)|(1<<v);if(!(used&both)){used|=both;loss+=d;}}
      if(cap-loss<required)return;
      const pv=1<<q,qu=1<<p;
      if(!(forced[p]&pv)){allowed[p]^=pv;visit();allowed[p]^=pv;}
      if(!(forced[q]&qu)){const f=forced[p];forced[p]|=pv;allowed[q]^=qu;visit();allowed[q]^=qu;forced[p]=f;}
      return;
    }
    let u=-1,min=Infinity,choices;
    for(let i=0;i<n;i++){
      if(allowed[i]===forced[i])continue;
      const possible=opt[i].filter(x=>x[1]+cap-weights[i]>=required);
      if(possible.length<min){u=i;min=possible.length;choices=possible;}
    }
    if(u<0){if(cap===required){assignments++;record(selected.slice());}return;}
    const prevA=allowed[u],prevF=forced[u];
    for(const [mask] of choices){
      let reverse=false;for(let b=mask;b;b&=b-1){let v=31-Math.clz32(b&-b);if(forced[v]&(1<<u)){reverse=true;break;}}
      if(reverse)continue;
      forced[u]=allowed[u]=mask;let changed=[];
      for(let b=mask;b;b&=b-1){let v=31-Math.clz32(b&-b);if(allowed[v]&(1<<u)){allowed[v]^=1<<u;changed.push(v);}}
      visit();for(const v of changed)allowed[v]^=1<<u;
    }
    forced[u]=prevF;allowed[u]=prevA;
  }
  visit();return {nodes,assignments};
}
function domainRows(n,ordinary,h,record){
  const threshold=n*(n-1)*(n-2)/6-ordinary.length-h;
  const full=(1<<n)-1,domains=[],forks=new Uint8Array(1<<n);
  for(let m=0;m<=full;m++){const d=pop(m);forks[m]=d*(d-1)/2;}
  for(let i=0;i<n;i++){
    const pairs=ordinary.filter(t=>t&(1<<i)).map(t=>t^(1<<i)),row=[];
    for(let m=0;m<=full;m++)if(!(m&(1<<i))&&pairs.every(p=>(m&p)!==p))row.push(m);
    row.sort((a,b)=>forks[b]-forks[a]);domains.push(row);
  }
  let nodes=0,assignments=0;
  function rec(d){
    nodes++;let changed;
    do{
      changed=false;const best=d.map(r=>forks[r[0]]),cap=best.reduce((a,b)=>a+b,0);
      if(cap<threshold)return;
      const no=d.map((row,i)=>Array.from({length:n},(_,j)=>{
        const m=row.find(m=>!(m&(1<<j)));
        return m===undefined? -1000:forks[m];
      }));
      const next=[];
      for(let i=0;i<n;i++){
        const r=[];
        for(const m of d[i]){
          let v=cap-best[i]+forks[m];
          if(v<threshold)break;
          for(let b=m;b;b&=b-1){let j=31-Math.clz32(b&-b);v-=best[j]-no[j][i];}
          if(v>=threshold)r.push(m);
        }
        if(!r.length)return;
        if(r.length<d[i].length)changed=true;
        next[i]=r;
      }
      d=next;
    }while(changed);
    let i=-1,small=Infinity;
    for(let j=0;j<n;j++)if(d[j].length>1&&d[j].length<small){small=d[j].length;i=j;}
    if(i<0){const rows=d.map(x=>x[0]);if(rows.reduce((s,m)=>s+forks[m],0)===threshold){assignments++;record(rows);}return;}
    for(const m of d[i]){const next=d.slice();next[i]=[m];rec(next);}
  }
  rec(domains);return {nodes,assignments};
}



const fs=require("node:fs");
const seed=[{n:4,edges:[7,11,13]}];let current=seed,trace=[];
for(const [n,minimum] of [[5,7],[6,13],[7,22],[8,35],[9,52],[10,74],[11,101]]){
 const max=Math.floor(n*Math.max(...current.map(p=>p.edges.length))/(n-3)),next=[];
 for(let target=minimum;target<=max;target++){
   const r=ordinaryLayer(current,target);trace.push([n,target,r.parents,r.nodes,r.labels,r.roster.length]);next.push(...r.roster);
 }current=next;
}
const results={};for(const E of [101,102]){
 const parents=current.filter(p=>p.edges.length===E);const count=[];
 for(const H of E===101?[7,8]:[0,1,2,3,4,5,6,7,8]){let nodes=0,other=0,types=0,directions=0;
  for(const g of parents){const a=[],b=[];const c=conflictRows(11,g.edges,H,r=>a.push(r.join(','))),s=domainRows(11,g.edges,H,r=>b.push(r.join(',')));
   if(a.sort().join(';')!==b.sort().join(';'))throw Error('independent directions disagree');
   nodes+=c.nodes;other+=s.nodes;types+=Number(a.length>0);directions+=a.length;
  }count.push({H,types,directions,nodes,independent:other});
 }
 results[E]={parents:parents.length,count};
}
console.log(JSON.stringify({trace,results}));
