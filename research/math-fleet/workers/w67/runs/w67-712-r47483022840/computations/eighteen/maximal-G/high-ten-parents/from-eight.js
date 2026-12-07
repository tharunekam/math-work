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

function layer(parents,target,accept) {
 const n=parents[0].n,pairs=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++)pairs.push((1<<i)|(1<<j));
 const P=pairs.length,ends=pairs.map(vertices),index=new Map(pairs.map((v,i)=>[v,i]));
 const keep=new Map();let nodes=0,labels=0,accepted=0;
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
     if(accept&&!accept(n+1,edges))return;accepted++;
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
 return {parents:parents.length,nodes,labels,accepted,roster:Array.from(keep.values())};
}

function model(n,word){
 const N=1<<n,F=N-1,pop=new Uint8Array(N);for(let i=1;i<N;i++)pop[i]=1+pop[i&(i-1)];
 const G=Array.from({length:n},(_,i)=>new Int32Array(n).map((_,j)=>F&~((1<<i)|(1<<j))));
 const T=[],degree=Array(n).fill(0);let idx=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(word[idx++]==='1'){
  const t=(1<<i)|(1<<j)|(1<<k);T.push(t);degree[i]++;degree[j]++;degree[k]++;G[i][j]&=~(1<<k);G[i][k]&=~(1<<j);G[j][i]&=~(1<<k);G[j][k]&=~(1<<i);G[k][i]&=~(1<<j);G[k][j]&=~(1<<i);
 }
 if(idx!==word.length)throw Error('word length');const options=G.map((g,i)=>{
  const o=[];function rec(mask,can){o.push(mask);for(let m=can;m;m&=m-1){const b=m&-m,v=31-Math.clz32(b);rec(mask|b,(m^b)&g[v]);}}
  rec(0,F^(1<<i));o.sort((x,y)=>pop[y]-pop[x]);return o;
 });
 const C=Array.from({length:n+1},(_,k)=>k*(k-1)/2);
 return {n,N,F,pop,G,T,degree,options,C};
}
function toWord(n,edges){const set=new Set(edges);let w='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)w+=set.has((1<<i)|(1<<j)|(1<<k))?'1':'0';return w;}
function fromWord(n,w){const edges=[];let p=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(w[p++]==='1')edges.push((1<<i)|(1<<j)|(1<<k));if(p!==w.length)throw Error('unexpected word width');return {n,edges};}
function maybe(n,edges,H){let M=model(n,toWord(n,edges)),required=n*(n-1)*(n-2)/6-edges.length-H;const {N,F,pop,options,C}=M,cache=options.map(()=>new Int16Array(N).fill(-1)),allow=options.map((_,i)=>F^(1<<i));
 function best(i,mask){let x=cache[i][mask];if(x>=0)return x;for(const m of options[i])if(!(m&~mask))return cache[i][mask]=m;throw Error();}
 const row=allow.map((m,i)=>best(i,m));function visit(){let sum=row.reduce((t,m)=>t+C[pop[m]],0);if(sum<required)return false;let used=0,lost=0,score=-1,pair;
   for(let i=0;i<n;i++)for(let z=row[i]&~((2<<i)-1);z;z&=z-1){const b=z&-z,j=31-Math.clz32(b);if(!(row[j]>>i&1))continue;
    const x=best(i,allow[i]^b),y=best(j,allow[j]^(1<<i)),dx=C[pop[row[i]]]-C[pop[x]],dy=C[pop[row[j]]]-C[pop[y]],v=100*Math.min(dx,dy)+dx+dy,u=b|(1<<i);if(!(u&used)&&dx&&dy){used|=u;lost+=Math.min(dx,dy);if(sum-lost<required)return false;}if(v>score){score=v;pair=[i,j,x,y];}
   }if(!pair)return true;
   for(const [i,j,m] of [[pair[0],pair[1],pair[2]],[pair[1],pair[0],pair[3]]]){let old=row[i];allow[i]^=1<<j;row[i]=m;const ok=visit();row[i]=old;allow[i]^=1<<j;if(ok)return true;}return false;}
 return visit();
}const fs=require('node:fs');const P=(fs.readFileSync(__dirname+'/n8e35.txt','utf8')+fs.readFileSync(__dirname+'/n8e36.txt','utf8')).trim().split(/\r?\n/).map(w=>fromWord(8,w));const nine=[];for(const e of [52,53,54])nine.push(...layer(P,e,(n,a)=>maybe(n,a,8)).roster);
for(const [e,h] of [[75,8],[74,8],[73,6]]){const output=[],seen=new Set;for(let first=0;first<nine.length;first+=100){const r=layer(nine.slice(first,first+100),e,(n,a)=>maybe(n,a,h));for(const p of r.roster){const w=toWord(10,p.edges);if(!seen.has(w)){seen.add(w);output.push(w);}}}if(output.join('\n')+'\n'!==fs.readFileSync(__dirname+'/e'+e+'.txt','utf8'))throw Error('roster disagreement '+e);console.log(e,h,output.length);}
