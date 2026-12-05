// Independent exact traversal of all deletion combinations at a given 40-point centre.
import {readFileSync,writeFileSync} from "node:fs";
function auditExchangeGraph(graph){
  const line=Array.from({length:90},(_,i)=>i),all=[];
  for(let first=0;first<90;first++)for(let second=first+1;3*second-2*first<90;second++){
    const d=second-first;all.push([first,second,second+d,second+2*d]);
  }
  const witnesses=[],pop=word=>line.filter(p=>((BigInt(word)>>BigInt(p))&1n)!==0n),counts=[];
  const processed=new Set(graph.classes.map(c=>c.center)),found=new Set(graph.seed_masks);
  for(const row of graph.classes){
    const P=pop(row.center),B=new Uint8Array(90);
    if(P.length!==40)throw Error("bad centre");for(const p of P)B[p]=1;
    const outsider=line.filter(i=>!B[i]),remain=new Int16Array(90),bad=[],inc=line.map(()=>[]);
    const affected=line.map(()=>[]);
    for(const a of all){
      const exterior=a.filter(i=>!B[i]);
      if(!exterior.length)throw Error("centre has a progression");
      if(exterior.length===1){
        const y=exterior[0],id=bad.length;bad.push({y,count:0});remain[y]++;
        for(const x of a)if(x!==y)inc[x].push(id);
      }else for(const x of exterior)affected[x].push(a);
    }
    const same=new Set(),above=new Set(),levels=Array(graph.radius+1).fill(0);
    function scan(start,removed){
      levels[removed]++;
      const available=outsider.filter(y=>remain[y]===0);
      if(available.length>=removed){
        function select(first,n){
          if(n===removed&&n>0||n===removed+1){
            const actual=line.filter(i=>B[i]);
            if(all.some(r=>r.every(i=>B[i])))throw Error("unblocked geometric row");
            const w=String(actual.reduce((m,i)=>m+(1n<<BigInt(i)),0n));
            (n===removed?same:above).add(w);
            if(n>removed)return;
          }
          if(n+available.length-first<removed)return;
          for(let i=first;i<available.length;i++){
            const x=available[i];B[x]=1;
            if(!affected[x].some(r=>r.every(t=>B[t])))select(i+1,n+1);
            B[x]=0;
          }
        }
        select(0,0);
      }
      if(removed===graph.radius)return;
      for(let j=start;j<P.length;j++){
        const x=P[j];B[x]=0;
        for(const id of inc[x])if(bad[id].count++===0)remain[bad[id].y]--;
        scan(j+1,removed+1);
        for(const id of inc[x])if(--bad[id].count===0)remain[bad[id].y]++;
        B[x]=1;
      }
    }
    scan(0,0);
    if(same.size!==row.neighbours.length||!row.neighbours.every(x=>same.has(x))||above.size!==row.larger.length||!row.larger.every(x=>above.has(x)))throw Error("neighbours disagree at "+row.center);
    for(const x of same)found.add(x);
    for(const x of above)witnesses.push(x);
    counts.push(levels);
  }
  if(found.size!==graph.discovered||processed.size!==graph.processed||graph.component_complete!==([...found].every(x=>processed.has(x))))throw Error("component mismatch");
  if(graph.component_complete)for(const row of graph.classes)for(const x of row.neighbours){
    if(!graph.classes.find(q=>q.center===x).neighbours.includes(row.center))throw Error("asymmetric edge");
  }
  return {radius:graph.radius,centres:processed.size,distinct_discovered:found.size,complete:graph.component_complete,undirected_edges:graph.component_complete?graph.classes.reduce((a,b)=>a+b.neighbours.length,0)/2:null,addition_witnesses:[...new Set(witnesses)],examined_deletions:counts.reduce((a,b)=>a+b.reduce((x,y)=>x+y,0),0),deletions_per_centre:counts[0]};
}
const [input,output]=process.argv.slice(2);
const result=auditExchangeGraph(JSON.parse(readFileSync(input)));
writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify(result));