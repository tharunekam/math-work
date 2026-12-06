import {readFile,writeFile} from "node:fs/promises";

async function liftCyclic(component,delay,widthLimit){
 const seedEdges=new Set(component.links.map(([a,b])=>a+","+b)),seeds=[...new Set(component.links.flat())];
 function next(input,d){for(let i=0;i<d;i++)input=(2n*input+1n)^(input|(input>>1n));return input>>2n;}
 let words=[],steps=[];
 for(const u of seeds){const d=delay[u%128];for(let tail=0;tail<2**(d+2);tail++){
   const input=BigInt(u)+BigInt(tail)*1048576n,y=Number(next(input,d)&1048575n);
   if(seedEdges.has(u+","+y))words.push(input);
 }}
 const levels=[];let retain=[],levelSum=seeds.reduce((n,u)=>n+2**(delay[u%128]+2),0);
 for(let w=20;w<=widthLimit;w++){
  if(words.length>1500000)return{steps,resource_limit:true};
  const mask=(1n<<BigInt(w))-1n,index=new Map(),names=[],adj=[],radj=[];
  const idx=v=>{let i=index.get(v);if(i!==undefined)return i;i=names.length;index.set(v,i);names.push(v);adj.push(new Set());radj.push(new Set());return i;};
  const endpoints=new Uint32Array(2*words.length);
  for(let t=0;t<words.length;t++){
   const input=words[t],u=input&mask,d=delay[Number(u&127n)],v=next(input,d)&mask,i=idx(u),j=idx(v);
   adj[i].add(j);radj[j].add(i);endpoints[2*t]=i;endpoints[2*t+1]=j;
  }
  const order=[],marked=new Uint8Array(names.length);
  for(let i=0;i<names.length;i++)if(!marked[i]){const work=[i];while(work.length){const x=work.pop();if(x<0){order.push(~x);continue}
    if(marked[x])continue;marked[x]=1;work.push(~x);for(const y of adj[x])if(!marked[y])work.push(y);
  }}
  const labels=new Int32Array(names.length);labels.fill(-1);const groups=[];
  for(let k=order.length-1;k>=0;k--){const v=order[k];if(labels[v]>=0)continue;const label=groups.length,stack=[v],list=[];labels[v]=label;
    while(stack.length){const x=stack.pop();list.push(x);for(const y of radj[x])if(labels[y]<0){labels[y]=label;stack.push(y);}}
    groups.push(list);
  }
  let live=new Set();const cGroups=groups.map((g,i)=>[g,i]).filter(([g])=>g.length>1||adj[g[0]].has(g[0]));
  for(const [g,i]of cGroups)live.add(i);
  retain=[];for(let i=0;i<words.length;i++){
    const a=labels[endpoints[2*i]],b=labels[endpoints[2*i+1]];if(a===b&&live.has(a))retain.push(words[i]);
  }
  const cyclic=cGroups.map(([g,id])=>({vertices:g.length,edges:g.reduce((n,x)=>n+[...adj[x]].filter(y=>labels[y]===id).length,0),projected_20_states:[...new Set(g.map(x=>Number(names[x]&1048575n)))].sort((a,b)=>a-b)})).sort((a,b)=>b.vertices-a.vertices);
  levels.push({w,groups:groups.map(g=>g.map(i=>String(names[i]))),edges:adj.flatMap((js,i)=>[...js].map(j=>[String(names[i]),String(names[j])]))});
  steps.push({width:w,expansions:levelSum,witnesses:words.length,vertices:names.length,edges:adj.reduce((n,v)=>n+v.size,0),retained_words:retain.length,components:groups.length,cyclic});
  if(!retain.length)break;const shift=BigInt(w);
  words=[];for(const input of retain){const d=delay[Number(input&127n)];words.push(input,input+(1n<<(shift+BigInt(d+2))));}
  levelSum=words.length;await new Promise(r=>setTimeout(r,0));
 }
 return{steps,levels,resource_limit:false};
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
 return{words,idx,offset,next,comp,count:c,summary:{width:20,coefficient:[17,2],possible_rows:count,comparisons,edges:next.length,components:c,cyclic}};
}



function rankRefinements(levels){
 let childMax=new Map(),tables=[];
 for(let l=levels.length-1;l>=1;l--){
   const {w,groups,edges}=levels[l],where=new Map(),base=groups.map(()=>0),height=groups.map(()=>0),out=groups.map(()=>new Set());
   for(let i=0;i<groups.length;i++)for(const z of groups[i]){const u=Number(z);where.set(u,i);height[i]=Math.max(height[i],childMax.get(u)||0,childMax.get(u+2**w)||0);}
   for(const [a,b]of edges){const i=where.get(Number(a)),j=where.get(Number(b));if(i===j)continue;if(i>=j)throw Error("SCC order");out[i].add(j);}
   for(let i=groups.length-1;i>=0;i--)for(const j of out[i])base[i]=Math.max(base[i],1+base[j]+height[j]);
   const table=[];childMax=new Map();for(let i=0;i<groups.length;i++)for(const z of groups[i]){const u=Number(z);childMax.set(u,base[i]+height[i]);if(base[i])table.push([u,base[i]]);}
   tables.unshift({width:w,edges:edges.length,rank_by_word:table.sort((a,b)=>a[0]-b[0]),maximum:Math.max(...childMax.values())});
 }
 const root=levels[0].groups.flat().map(Number);return{tables,internalMaximum:Math.max(...root.flatMap(x=>[childMax.get(x)||0,childMax.get(x+1048576)||0]))};
}

function rankGlobal(g,inner){
 const {words,offset,next,comp,count}=g,base=new Uint16Array(count),height=new Uint16Array(count);
 base.fill(1);const critical=g.summary.cyclic[0].links[0][0],cc=comp[words.indexOf(critical)];height[cc]=inner.internalMaximum;
 const incoming=Array.from({length:count},()=>[]);for(let i=0;i<words.length;i++)for(let j=offset[i];j<offset[i+1];j++){
   const ci=comp[i],cj=comp[next[j]];if(ci===cj)continue;if(ci>=cj)throw Error("order");incoming[cj].push(ci);
 }
 for(let j=count-1;j>=0;j--)for(const i of incoming[j])base[i]=Math.max(base[i],1+base[j]+height[j]);
 const rank=new Uint16Array(1048576),hist={};let max=0;
 for(let i=0;i<words.length;i++){const v=base[comp[i]];rank[words[i]]=v;max=Math.max(max,v+height[comp[i]]);hist[v]=(hist[v]||0)+1;}
 return{rank,max,hist,critical_base:base[cc],critical_height:height[cc]};
}

async function verifyStrict(data,delays,rank,inner,critical){
 const size=1048576,mask=size-1,mask29=2**29-1,V=new Uint8Array(size),table=data.decision_diagram;
 for(let w=0;w<size;w++){let i=table.root;while(i>=7){const z=table.nodes[i-7];i=(w>>>z.variable)&1?z.hi:z.lo;}V[w]=i;}
 const partial=inner.tables.map(z=>[2**z.width-1,new Map(z.rank_by_word)]),isCritical=new Set(critical);
 function R(w){let r=rank[w&mask];for(const [m,t] of partial)r+=t.get(w&m)||0;if(r>75)throw Error("rank bound");return r;}
 function tiny(w,d){for(let i=0;i<d;i++)w=(((w<<1)|1)^(w|(w>>>1)))>>>0;return (w>>>2)&mask;}
 function large(word,d){let lo=word>>>0,hi=Math.floor(word/4294967296);for(let i=0;i<d;i++){
   const a=(((lo<<1)|1)^(lo|(lo>>>1)|(hi<<31)))>>>0;
   hi=(((hi<<1)|(lo>>>31))^(hi|(hi>>>1)))>>>0;lo=a;
  }return ((lo>>>2)|(hi<<30))&mask29;}
 function independent(word,d){let y=BigInt(word);for(let i=0;i<d;i++)y=(2n*y+1n)^(y|(y>>1n));return Number((y>>2n)&BigInt(mask29));}
 let refs=0;for(let i=0;i<65536;i++){const w=(i*71386591+78236599)%2**40,d=6+i%4;if(large(w,d)!==independent(w,d))throw Error("two-limb reset differs");refs++;}
 const hist={};let high=0,tight=0,deep=0,ext=0,min=1000,maxRank=0,greatest=0;
 for(let w=0;w<size;w++){const d=delays[w%128];if(d<6)continue;
   for(let tail=0;tail<2**(d+2);tail++){
     const input=w+tail*size,y=tiny(input,d),slack=17+V[w]-2*d-V[y];high++;
     hist[slack]=(hist[slack]||0)+1;if(slack<0)throw Error("invalid coarse inequality");if(slack!==0)continue;tight++;
     if(rank[w]>rank[y]+(isCritical.has(y)?inner.internalMaximum:0))continue;
     deep++;for(let hi=0;hi<512;hi++){const full=input+hi*2**(20+d+2),dest=large(full,d);
       if((dest&mask)!==y)throw Error("projection");const from=R(full&mask29),to=R(dest);min=Math.min(min,from-to);maxRank=Math.max(maxRank,from,to);greatest=Math.max(greatest,76*(2*d+V[y]-V[w])+to-from);ext++;
       if(from<=to)throw Error("rank does not decrease "+[w,y,full,from,to]);
     }
   }
   if((w%65536)===0)await new Promise(r=>setTimeout(r,0));
 }
 return{high_completions:high,tight_completions:tight,coarse_rank_suffices:tight-deep,depth_sensitive_completions:deep,full_29_bit_checks:ext,reference_40_bit_inputs:refs,slack_histogram:hist,minimum_rank_loss_when_refined:min,largest_refined_rank_observed:maxRank,max_refined_left_minus_old:greatest};
}

function weightedDiagram(tab,base,inner,seeds,K){
 const n=2**20,crit=new Set(seeds),extra=inner.tables.map(z=>[2**z.width-1,new Map(z.rank_by_word)]),V=new Uint8Array(n);for(let w=0;w<n;w++){let j=tab.root;while(j>=7){const a=tab.nodes[j-7];j=(w>>>a.variable)&1?a.hi:a.lo;}V[w]=j;}
 const score=(w,x)=>{let a=base[w];if(crit.has(w))for(const [m,t]of extra)a+=t.get(x&m)||0;return K*V[w]+a;};let max=0;for(let w=0;w<n;w++){if(!crit.has(w)){max=Math.max(max,score(w,w));continue}for(let h=0;h<512;h++)max=Math.max(max,score(w,w+n*h));}
 const terminals=max+1,nodes=[],keys=new Map();function join(bit,l,r){if(l===r)return l;const k=bit+","+l+","+r;let id=keys.get(k);if(id===undefined){id=terminals+nodes.length;nodes.push([bit,l,r]);keys.set(k,id);}return id;}
 let layer=new Uint32Array(n);for(let w=0;w<n;w++){if(!crit.has(w)){layer[w]=score(w,w);continue}let high=Uint32Array.from({length:512},(_,h)=>score(w,w+n*h));
  for(let b=28;b>=20;b--){const half=high.length/2,out=new Uint32Array(half);for(let i=0;i<half;i++)out[i]=join(b,high[i],high[i+half]);high=out;}layer[w]=high[0];}
 for(let b=19;b>=0;b--){const half=layer.length/2,out=new Uint32Array(half);for(let i=0;i<half;i++)out[i]=join(b,layer[i],layer[i+half]);layer=out;}
 const root=layer[0];let cross=0;for(let w=0;w<n;w++){for(let h=0;h<(crit.has(w)?512:1);h++){const x=w+h*n;let p=root;while(p>=terminals){const [b,l,r]=nodes[p-terminals];p=(x>>>b)&1?r:l;}if(p!==score(w,x))throw Error("combined rank mismatch");cross++;}}
 return{terminals,nodes,root,all_adaptive_prefixes_rechecked:cross,scale:K};
}

function leanWeighted(bdd){
 const {terminals,nodes,root}=bdd,bits=Math.ceil(Math.log2(root+1)),nodeWidth=5+2*bits,capacity=2**bits,upper=32*capacity;
 let num=0n;for(let i=nodes.length-1;i>=0;i--){const [b,l,r]=nodes[i];num=(num<<BigInt(nodeWidth))+BigInt(b+32*l+upper*r);}
 return`import Init

/-! A 29-cell score for strict improvement on the 17/2 moving-pair bound.
The decision diagram uses ${nodes.length.toLocaleString("en-US")} nonterminal records; each stores one
input-bit index and two ${bits}-bit child references. -/
namespace W51.StrictPairPotential

private def nodes : Nat := 0x${num.toString(16)}
private def code (node : Nat) : Nat := nodes >>> (${nodeWidth}*(node-${terminals}))
def bitIndex (node : Nat) : Nat := (code node%32)%29
def low (node : Nat) : Nat := (code node/32)%${capacity}
def high (node : Nat) : Nat := (code node/${upper})%${capacity}

def read (word : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | fuel+1,node => if node<${terminals} then node else
      read word fuel (if word.testBit (bitIndex node) then high node else low node)

private theorem read_bound (word fuel node : Nat) : read word fuel node<${terminals} := by
  induction fuel generalizing node with
  | zero => change 0<${terminals}; decide
  | succ fuel ih =>
    change (if node<${terminals} then node else
      read word fuel (if word.testBit (bitIndex node) then high node else low node))<${terminals}
    split
    · assumption
    · exact ih _

private theorem read_mod (word fuel node : Nat) :
    read (word%2^29) fuel node=read word fuel node := by
  induction fuel generalizing node with
  | zero => rfl
  | succ fuel ih =>
    change (if node<${terminals} then node else read (word%2^29) fuel
      (if (word%2^29).testBit (bitIndex node) then high node else low node))=
      (if node<${terminals} then node else read word fuel
      (if word.testBit (bitIndex node) then high node else low node))
    by_cases leaf : node<${terminals}
    · simp only [if_pos leaf]
    · have inside : bitIndex node<29 := Nat.mod_lt _ (by decide)
      have bit : (word%2^29).testBit (bitIndex node)=word.testBit (bitIndex node) := by
        rw [Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and]
      simp only [if_neg leaf,bit,ih]

def potential (word : Nat) : Nat := read word 30 ${root}

theorem potential_bound (word : Nat) : potential word≤${terminals-1} := by
  have bound := read_bound word 30 ${root}
  change read word 30 ${root}≤${terminals-1}
  omega

theorem potential_mod (word : Nat) : potential word=potential (word%2^29) :=
  (read_mod word 30 ${root}).symm

#print axioms potential
#print axioms potential_bound
#print axioms potential_mod
end W51.StrictPairPotential
`;
}

const [optimal,critical,delaySource,emitLean]=process.argv.slice(2);
if(!optimal||!critical||!delaySource)throw Error("Supply optimal-pair-twenty.json, critical-cycle-compatibility.json and W51BlackPairDelay.lean; optionally supply a Lean output path");
const coarse=JSON.parse(await readFile(optimal,"utf8")).table, archived=JSON.parse(await readFile(critical,"utf8")).all_critical_components;
const packed=BigInt((await readFile(delaySource,"utf8")).match(/private def table : Nat := (\d+)/)[1]),delay=Array.from({length:128},(_,i)=>Number(packed>>BigInt(4*i)&15n));
const graph=await criticalComponents(coarse,delay);
if(JSON.stringify(graph.summary)!==JSON.stringify(archived))throw Error("critical graph manifest differs");
const component=graph.summary.cyclic[0],seeds=[...new Set(component.links.flat())].sort((a,b)=>a-b);
const lifted=await liftCyclic(component,delay,29);if(lifted.steps.at(-1).cyclic.length)throw Error("cycle persists");
const inner=rankRefinements(lifted.levels),ranked=rankGlobal(graph,inner);
if(ranked.max!==75||inner.internalMaximum!==57)throw Error("rank changed");
const checked=await verifyStrict(coarse,delay,ranked.rank,inner,seeds);
const diagram=weightedDiagram(coarse.decision_diagram,ranked.rank,inner,seeds,76);
if(diagram.terminals!==528||diagram.nodes.length!==7848)throw Error("score diagram changed");
if(emitLean)await writeFile(emitLean,leanWeighted(diagram));
const result={coefficient:{numerator:1291,denominator:152},cap:527,coarse_critical_graph:{states:87433,edges:334393,cyclic_states:48},levels:lifted.steps,refinements:lifted.levels,rank_tables:inner,coarse_rank:{max:ranked.max,hist:ranked.hist,critical_base:ranked.critical_base,critical_height:ranked.critical_height},exhaustive:checked,diagram:{terminals:diagram.terminals,nodes:diagram.nodes.length,root:diagram.root,adaptive_prefixes:diagram.all_adaptive_prefixes_rechecked},arrival:"floor((1291*n+527)/152)",period_exclusion:"987*P+5678 <= 1595*r",arithmetic_boundary:{P:1544,r:959,required:960},kernel_verified:false,root_proved:false};
console.log(JSON.stringify(result,null,2));
