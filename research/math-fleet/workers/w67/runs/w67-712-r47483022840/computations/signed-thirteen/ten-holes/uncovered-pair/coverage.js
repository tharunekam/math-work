"use strict";
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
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

function introduceUncovered(oldFamilies,target) {
 const n=oldFamilies[0].n,classes=new Map();let flags=0,subsets=0,labels=0;
 for(const graph of oldFamilies)for(let mate=0;mate<n;mate++){
  flags++;const verticesLeft=Array.from({length:n},(_,i)=>i).filter(i=>i!==mate),pairs=[],pairIndex=new Map();
  for(const a of verticesLeft)for(const b of verticesLeft)if(b<a){const p=(1<<a)|(1<<b);pairIndex.set(p,pairs.length);pairs.push(p);}
  const localTriangles=graph.edges.filter(m=>!(m&(1<<mate))).map(m=>vertices(m).reduce((s,i)=>s|1<<pairIndex.get(m^(1<<i)),0));
  const add=target-graph.edges.length;
  for(let m=0;m<1<<pairs.length;m++)if(pop(m)===add){
   subsets++;if(localTriangles.some(t=>(m&t)===t))continue;labels++;
   const e=graph.edges.concat(vertices(m).map(k=>pairs[k]|1<<n)),tag=canonOrd(n+1,e);if(!classes.has(tag.key))classes.set(tag.key,{n:n+1,edges:tag.holes});
  }
 }
 return {flags,subsets,labels,roster:Array.from(classes.values())};
}

function preserveUncovered(input,target){
 const n=input[0].n,mask=[],index=new Map(),seen=new Map();let nodes=0,labels=0,flags=0;
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const m=(1<<i)|(1<<j);index.set(m,mask.length);mask.push(m);}
 for(const g of input)for(const [p,zero] of index){
  if(g.edges.some(t=>(t&p)===p))continue;flags++;const state=Array(mask.length).fill(0);state[zero]=-1;
  const triangles=g.edges.map(t=>vertices(t).map(i=>index.get(t^(1<<i))));
  const missing=mask.length-(target-g.edges.length);if(missing<1)continue;
  function emit(){labels++;const e=g.edges.concat(mask.filter((m,k)=>state[k]>=0).map(m=>m|(1<<n))),tag=canonOrd(n+1,e);
   if(!seen.has(tag.key))seen.set(tag.key,{n:n+1,edges:tag.holes});
  }
  function fill(k,left){if(!left){emit();return;}for(let j=k;j<=mask.length-left;j++)if(!state[j]){state[j]=-1;fill(j+1,left-1);state[j]=0;}}
  function rec(left){nodes++;let group=null,must=0;const used=new Uint8Array(mask.length);
   for(const t of triangles){if(t.some(k=>state[k]===-1))continue;const free=t.filter(k=>!state[k]);if(!free.length)return;
     if(!group||free.length<group.length)group=free;
     if(free.every(k=>!used[k])){must++;if(must>left)return;for(const k of free)used[k]=1;}
   }if(!group){fill(0,left);return;}for(const k of group){state[k]=-1;rec(left-1);state[k]=1;}for(const k of group)state[k]=0;
  }
  rec(missing-1);
 }
 return {flags,nodes,labels,roster:Array.from(seen.values())};
}
function binaryCoveredLinkCensus(graphs,target){
  const classes=new Map();
  let flags=0,nodes=0,labels=0;
  for(const graph of graphs){
    const n=graph.n, pairs=[];
    for(let v=0;v<n;v++)for(let w=0;w<v;w++)pairs.push((1<<v)|(1<<w));
    const membership=new Set(graph.edges),codeg=p=>graph.edges.reduce((c,t)=>c+((t&p)===p),0);
    pairs.sort((a,b)=>codeg(b)-codeg(a)||a-b);
    for(const p0 of pairs.filter(p=>codeg(p)===0)){
      flags++;const links=pairs.filter(p=>p!==p0),index=new Map(links.map((p,i)=>[p,i]));
      const constraints=graph.edges.map(t=>vertices(t).map(j=>index.get(t^(1<<j)))).filter(tr=>tr.every(x=>x!==undefined));
      const incident=links.map((p,i)=>constraints.filter(tr=>tr.includes(i)).map(tr=>tr.filter(j=>j!==i)));
      const status=new Int8Array(links.length);
      const degree=target-graph.edges.length;
      function visit(k,used){
        nodes++;
        if(used===degree){
          labels++;
          const ext=graph.edges.concat(links.filter((p,j)=>status[j]===1).map(p=>p|(1<<n)));
          const tag=canonOrd(n+1,ext);if(!classes.has(tag.key))classes.set(tag.key,{n:n+1,edges:tag.holes});
          return;
        }
        if(links.length-k<degree-used)return;
        let opp=0,optimistic=0;
        for(let j=k;j<links.length;j++){
          if(incident[j].some(([x,y])=>status[x]===1&&status[y]===1)){if(j===k)opp=1;}
          else optimistic++;
        }
        if(optimistic<degree-used)return;
        if(!opp){status[k]=1;visit(k+1,used+1);status[k]=0;}
        visit(k+1,used);
      }
      visit(0,0);
    }
  }
  return {flags,nodes,labels,roster:[...classes.values()]};
}function verifyUncovered(fullCheck=false){
 const counts=[], mk=graphs=>graphs.map(g=>g.edges.join(",")).sort().join(";");
 function requireIt(ok,message){if(!ok)throw Error(message);}
 function step(n,parents,low,high){
   let result=[];for(let edges=low;edges<=high;edges++){const g=ordinaryLayer(parents,edges);
     counts.push([n,edges,parents.length,g.nodes,g.labels,g.roster.length]);result=result.concat(g.roster);}
   return result;
 }
 const four=[{n:4,edges:[7,11,13]}];
 const five=step(5,four,7,7),six=step(6,five,13,14),seven=step(7,six,22,24);
 const eight=step(8,seven.filter(g=>g.edges.length===23),36,36);
 const nine=step(9,eight,54,54);
 requireIt(five.length===1 && six.length===8 && seven.length===90 && eight.length===6 && nine.length===2,"ordinary high catalogues");
 const markedSeven=introduceUncovered(six.filter(g=>g.edges.length===14),22);
 const markedEight=introduceUncovered(seven,34);
 const markedNine=preserveUncovered(markedEight.roster,51);
 const markedTen=preserveUncovered(markedNine.roster,73);
 const secondNine=binaryCoveredLinkCensus(markedEight.roster,51),secondTen=binaryCoveredLinkCensus(secondNine.roster,73);
 requireIt(markedSeven.labels===0 && markedEight.labels===4 && markedEight.roster.length===3,"small marked bootstrap");
 requireIt(markedNine.labels===7 && markedNine.roster.length===3 && markedTen.labels===0,"marked upper layers");
 requireIt(secondNine.labels===markedNine.labels && mk(secondNine.roster)===mk(markedNine.roster) &&
   secondTen.labels===0,"independent binary search");
 let largeCrosscheck=null;
 if(fullCheck){
   const allEight=ordinaryLayer(seven,34);
   const withPair=allEight.roster.filter(g=>{for(let j=0;j<g.n;j++)for(let i=0;i<j;i++){
     const p=1<<i|1<<j;if(g.edges.every(t=>(t&p)!==p))return true;
   }return false;});
   requireIt(allEight.roster.length===14301 && mk(withPair)===mk(markedEight.roster),"complete E34 roster");
   largeCrosscheck={labels:allEight.labels,classes:allEight.roster.length,uncovered:withPair.length};
 }
 return {ordinary:counts,small:[markedSeven,markedEight],preserving:[markedNine,markedTen],binary:[secondNine,secondTen],largeCrosscheck};
}

if(require.main===module)console.log(JSON.stringify(verifyUncovered(process.argv.includes("--full")),null,2));
module.exports={verifyUncovered};
