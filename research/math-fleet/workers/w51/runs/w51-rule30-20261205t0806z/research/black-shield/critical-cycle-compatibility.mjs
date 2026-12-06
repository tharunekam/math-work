import {readFile} from "node:fs/promises";

async function pairedCycle(cycle){
 const mask=(1n<<20n)-1n,size=mask+1n;
 function reset(row,d){for(let k=0;k<d;k++)row=(2n*row+1n)^(row|(row>>1n));return row>>2n;}
 const results=[];
 for(let i=0;i<cycle.length;i++){
    const x=cycle[i],y=cycle[(i+1)%cycle.length];
    const first=[];let accepted=0,secondChecks=0,smallest=null,firstConcrete=null;
    const width=x.delay+y.delay+4;
    for(let lo=0;lo<2**(x.delay+2);lo++){
      let word=BigInt(x.word)+BigInt(lo)*size;
      if(Number(reset(word,x.delay)&mask)!==x.next)continue;first.push(lo);
      for(let hi=0;hi<2**(y.delay+2);hi++){
        const initial=word+(BigInt(hi)<<BigInt(20+x.delay+2));
        const r=reset(initial,x.delay);secondChecks++;
        const next=reset(r,y.delay);
        if(Number(next&mask)===y.next){accepted++;if(smallest===null||initial<BigInt(smallest))smallest=String(initial);
          if(lo===x.tail&&Number((r>>20n)&((1n<<BigInt(y.delay+2))-1n))===y.tail){if(firstConcrete===null)firstConcrete=String(initial);}
        }
      }
    }
    results.push({state:x.word,following:x.next,third:y.next,initial_width:20+width,
       all_initial_completions:2**width,first_completions:first.length,
       second_transitions:secondChecks,two_step_completions:accepted,smallest,chosen_tails_compatible:firstConcrete});
    await new Promise(r=>setTimeout(r,0));
 }
 return results;
}

function liftCycle(cycle,extra){
 const size=2**(20+extra),low=2**20-1,lanes=2**extra,edges=[],counts=[];
 for(let i=0;i<cycle.length;i++){
    const step=cycle[i],byLane=[];let count=0;
    for(let e=0;e<lanes;e++){
       const from=BigInt(step.word+(1<<20)*e),destinations=new Set();
       for(let tail=0;tail<2**(step.delay+2);tail++){
         let v=from+BigInt(size)*BigInt(tail);
         for(let k=0;k<step.delay;k++)v=(2n*v+1n)^(v|(v>>1n));
         const read=Number((v>>2n)%BigInt(size));
         if((read&low)===step.next)destinations.add(Math.floor(read/(1<<20)));
       }
       count+=destinations.size;byLane.push([...destinations]);
    }edges.push(byLane);counts.push(count);
 }
 const count=cycle.length*lanes,indeg=new Int32Array(count),succ=[];
 for(let i=0;i<cycle.length;i++)for(let e=0;e<lanes;e++){const nodes=edges[i][e].map(f=>((i+1)%cycle.length)*lanes+f);succ.push(nodes);for(const n of nodes)indeg[n]++;}
 const order=[];for(let n=0;n<count;n++)if(indeg[n]===0)order.push(n);
 let longest=0;const depth=new Uint16Array(count);
 for(let k=0;k<order.length;k++){const v=order[k];for(const n of succ[v]){depth[n]=Math.max(depth[n],depth[v]+1);longest=Math.max(longest,depth[n]);if(--indeg[n]===0)order.push(n);}}
 return{extra,counts,cycle_possible:order.length<count,longest_if_acyclic:order.length===count?longest:null,edges};
}

async function criticalComponents(data,delay){
 const size=2**20,mask=size-1,{root,nodes}=data.decision_diagram,score=new Uint8Array(size);
 const profiles={6:new Uint32Array(4096),7:new Uint32Array(2048),8:new Uint32Array(1024),9:new Uint32Array(512)};
 for(let w=0;w<size;w++){
   let n=root;while(n>=7){const q=nodes[n-7];n=(w>>>q.variable)&1?q.hi:q.lo;}score[w]=n;
   for(let d=6;d<=9;d++)profiles[d][w&(profiles[d].length-1)]|=1<<n;
 }
 function reset(w,d){for(let k=0;k<d;k++)w=(((w<<1)|1)^(w|(w>>>1)))>>>0;return(w>>>2)&mask;}
 const idx=new Int32Array(size);idx.fill(-1);let words=[];
 for(let w=0;w<size;w++){const d=delay[w%128],v=17+score[w]-2*d;if(d>=6&&v>=0&&v<=6&&(profiles[d][reset(w,d)&(profiles[d].length-1)]&(1<<v))){idx[w]=words.length;words.push(w);}}
 const next=[],offset=[0],incoming=new Int32Array(words.length);let comparisons=0;
 for(let i=0;i<words.length;i++){const w=words[i],d=delay[w%128],v=17+score[w]-2*d,neighbors=new Set();
   for(let t=0;t<2**(d+2);t++){const u=reset(w+t*size,d),j=idx[u];comparisons++;if(j>=0&&score[u]===v)neighbors.add(j);}
   for(const j of neighbors){next.push(j);incoming[j]++;}offset.push(next.length);
   if(i%512===511)await new Promise(r=>setTimeout(r,0));
 }
 const count=words.length,revOff=new Int32Array(count+1);for(let i=0;i<count;i++)revOff[i+1]=revOff[i]+incoming[i];
 const cursor=revOff.slice(),prev=new Int32Array(next.length);
 for(let i=0;i<count;i++)for(let j=offset[i];j<offset[i+1];j++)prev[cursor[next[j]]++]=i;
 const seen=new Uint8Array(count),order=[];
 for(let start=0;start<count;start++)if(!seen[start]){
   const vs=[start],edge=[offset[start]];seen[start]=1;
   while(vs.length){const k=vs.length-1,v=vs[k];if(edge[k]===offset[v+1]){vs.pop();edge.pop();order.push(v);continue;}
     const j=next[edge[k]++];if(!seen[j]){seen[j]=1;vs.push(j);edge.push(offset[j]);}
   }
 }
 const comp=new Int32Array(count);comp.fill(-1);const cyclic=[];let c=0;
 for(let k=order.length-1;k>=0;k--){
   const start=order[k];if(comp[start]>=0)continue;
   const members=[],q=[start];comp[start]=c;
   while(q.length){const v=q.pop();members.push(v);for(let i=revOff[v];i<revOff[v+1];i++){
       const j=prev[i];if(comp[j]<0){comp[j]=c;q.push(j);}
   }}
   const links=[];for(const v of members)for(let i=offset[v];i<offset[v+1];i++)if(comp[next[i]]===c)links.push([words[v],words[next[i]]]);
   if(links.length)cyclic.push({states:members.length,edges:links.length,links});
   c++;
 }
 return{width:20,coefficient:[17,2],possible_rows:count,comparisons,edges:next.length,components:c,cyclic};
}

async function liftComponent(scc,delay,extra){
 const low=2**20-1,lanes=2**extra,modulus=1n<<BigInt(20+extra),words=[...new Set(scc.links.flat())].sort((a,b)=>a-b);
 const idx=new Map(words.map((v,i)=>[v,i])),allowed=words.map(()=>new Set());
 for(const [v,w] of scc.links)allowed[idx.get(v)].add(w);
 const n=words.length*lanes,edges=Array.from({length:n},()=>[]),incoming=new Int32Array(n);let checks=0,count=0;
 for(let i=0;i<words.length;i++){const w=words[i],d=delay[w%128];
  for(let e=0;e<lanes;e++){const seen=new Set(),from=BigInt(w+2**20*e),v=i*lanes+e;
    for(let t=0;t<2**(d+2);t++){
      let x=from+modulus*BigInt(t);
      for(let k=0;k<d;k++)x=(2n*x+1n)^(x|(x>>1n));
      const y=Number((x>>2n)%modulus),base=y&low;checks++;
      if(allowed[i].has(base))seen.add(idx.get(base)*lanes+Math.floor(y/2**20));
    }
    for(const to of seen){edges[v].push(to);incoming[to]++;count++;}
  }
  if(i%4===3)await new Promise(r=>setTimeout(r,0));
 }
 const queue=[],depth=new Int32Array(n);for(let i=0;i<n;i++)if(incoming[i]===0)queue.push(i);
 let length=0;for(let k=0;k<queue.length;k++){const from=queue[k];for(const to of edges[from]){
   depth[to]=Math.max(depth[to],depth[from]+1);length=Math.max(length,depth[to]);if(--incoming[to]===0)queue.push(to);
 }}
 const result={width:20+extra,vertices:n,edges:count,checks,peeled:queue.length,cycle:queue.length<n,max_length:queue.length===n?length:null};
 if(result.cycle){
   const parent=new Int32Array(n);parent.fill(-1);for(let i=0;i<n;i++)if(incoming[i]>0)for(const j of edges[i])if(incoming[j]>0)parent[j]=i;
   let v=parent.findIndex(x=>x>=0);const visited=new Map();while(!visited.has(v)){visited.set(v,visited.size);v=parent[v];}
   result.example=[...visited.keys()].slice(visited.get(v)).reverse().map(i=>words[Math.floor(i/lanes)]+2**20*(i%lanes));
 }
 return result;
}

const [dataPath,delayPath]=process.argv.slice(2);
if(!dataPath||!delayPath)throw Error("Supply optimal-pair-twenty.json and W51BlackPairDelay.lean");
const data=JSON.parse(await readFile(dataPath,"utf8"));
const table=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(table>>BigInt(4*i)&15n));
const scc=await criticalComponents(data.table,delay);
if(scc.cyclic.length!==1)throw Error("unexpected critical component count");
const lifted=[];for(let extra=1;extra<=8;extra++)lifted.push(await liftComponent(scc.cyclic[0],delay,extra));
console.log(JSON.stringify({paired:await pairedCycle(data.cycle),extensions:[1,2].map(i=>liftCycle(data.cycle,i)),scc,lifted},null,2));
