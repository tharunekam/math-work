import {readFile,writeFile,mkdir} from "node:fs/promises";
import {join} from "node:path";
import {pathToFileURL} from "node:url";

async function adaptiveGraph(delay,split,threshold,scales){
 const size=1048576,mask=size-1,idx=new Int32Array(size);idx.fill(-3);
 const splitSets=split.map(z=>new Set(z.states)),extras=new Map(),states=[],widths=[],labels=[];
 function nextSmall(x,d){for(let k=0;k<d;k++)x=(((x<<1)|1)^(x|(x>>>1)))>>>0;return (x>>>2)&mask;}
 function nextLarge(word,d){let lo=word>>>0,hi=Math.floor(word/4294967296);for(let i=0;i<d;i++){const a=(((lo<<1)|1)^(lo|(lo>>>1)|(hi<<31)))>>>0;hi=(((hi<<1)|(lo>>>31))^(hi|(hi>>>1)))>>>0;lo=a;}return ((lo>>>2)|(hi<<30))&536870911;}
 function leaf(p,w){if(splitSets[w-20].has(p)){leaf(p,w+1);leaf(p+2**w,w+1);return}
  const d=delay[p%128],q=delay[nextSmall(p,d)%128];const id=(d>=threshold&&q>=threshold)?states.length:-1-d;
  if(id>=0){states.push(p);widths.push(w);labels.push(d);}
  if(w===20)idx[p]=id;else extras.set(2**w+p,id);
 }
 for(let p=0;p<size;p++)leaf(p,20);
 function decode(x,width){const t=x&mask;if(!splitSets[0].has(t))return idx[t];
   for(let k=21;k<=width;k++){const u=x&(2**k-1);if(!splitSets[k-20].has(u))return extras.get(2**k+u);}
   return -99;
 }
 const offset=new Uint32Array(states.length+1),blocks=[];let page=new Int32Array(65536),at=0,edgeCount=0;
 const insert=j=>{page[at++]=j;if(at===page.length){blocks.push(page);page=new Int32Array(65536);at=0;}edgeCount++;};
 let probes=0,added=0,unresolved=0;
 for(let i=0;i<states.length;i++){
   const p=states[i],w=widths[i],d=labels[i],sizeHere=2**w,neighbors=new Set();
   for(let tail=0;tail<2**(d+2);tail++){const x=p+tail*sizeHere,yn=w===20?nextSmall(x,d):nextLarge(x,d);probes++;
     const leafId=decode(yn,w);if(leafId!==-99){if(leafId===undefined)throw Error("undefined leaf");neighbors.add(leafId);continue;}
     unresolved++;const step=2**(w+d+2);for(let high=0;high<2**(29-w);high++){
       const y=nextLarge(x+high*step,d),id=decode(y,29);if(id===undefined||id===-99)throw Error("bad upper width");neighbors.add(id);added++;
     }
   }
   for(const j of neighbors)insert(j);offset[i+1]=edgeCount;if((i&2047)===2047)await new Promise(r=>setTimeout(r,0));
 }
 const edges=new Int32Array(edgeCount);blocks.forEach((p,i)=>edges.set(p,i*65536));edges.set(page.subarray(0,at),blocks.length*65536);
 function solve(a,b){
  const cap=b-(threshold-1)*a,v=new Int32Array(states.length);let rounds=0,mx=0;
  for(;;){let changed=0;rounds++;for(let i=0;i<v.length;i++){
    let best=0;for(let p=offset[i];p<offset[i+1];p++){const j=edges[p];best=Math.max(best,j>=0?v[j]:Math.max(0,a*(-1-j)-b));}
    const n=a*labels[i]-b+best;if(n>v[i]){v[i]=n;changed++;mx=Math.max(mx,n);if(mx>cap)return{a,b,ok:false,rounds,max:mx,cap};}
   }
   if(!changed)return {a,b,ok:true,rounds,max:mx,cap,v};
  }
 }
 const trials=[];let best=null;async function attempt(a,b){const z=solve(a,b),{v,...row}=z;trials.push(row);
  if(z.ok&&(!best||b*best.a<best.b*a))best=z;await new Promise(r=>setTimeout(r,0));return z.ok;}
 for(const [a,b]of scales)await attempt(a,b);
 let a=1000,lo=8000,hi=8500;
 while(hi-lo>1){const b=Math.floor((lo+hi)/2);if(await attempt(a,b))hi=b;else lo=b;}
 const candidates=[];for(let q=1;q<=128;q++){const n=Math.ceil(lo*q/1000);for(let p=n;p<=Math.ceil(hi*q/1000);p++)if(p/q>lo/1000&&p/q<=hi/1000)candidates.push([q,p]);}
 candidates.sort((x,y)=>x[1]*y[0]-y[1]*x[0]||x[0]-y[0]);for(const [q,p]of candidates)if(await attempt(q,p))break;
 if(!best)return{states:states.length,edgeCount,probes,added,unresolved,threshold,trials};
 const values=Array.from({length:size},(_,p)=>{let i=idx[p];return i>=0?best.v[i]:i===-3&&splitSets[0].has(p)?0:Math.max(0,best.a*(-1-i)-best.b);});
 const more=[];for(const [key,i]of extras)more.push([key,i>=0?best.v[i]:Math.max(0,best.a*(-1-i)-best.b)]);
 const {v,...winner}=best;return{states:states.length,edgeCount,probes,added,unresolved,threshold,trials,winner,values,more};
}

function graphDiagram(base,extra,sets){
 const split=new Set(sets[0].states),ext=new Map(extra),n=1048576,all=[];
 for(const s of split){const high=[];for(let h=0;h<512;h++){const x=s+h*n;let found=false;for(let k=21;k<=29;k++){const key=2**k+(x&(2**k-1));if(ext.has(key)){high.push(ext.get(key));found=true;break;}}if(!found)throw Error("unclassified adaptive leaf");}all.push([s,high]);}
 let max=0;for(const x of base)max=Math.max(x,max);for(const [,hs]of all)for(const x of hs)max=Math.max(x,max);
 const terminals=max+1,nodes=[],unique=new Map();function join(bit,lo,hi){if(lo===hi)return lo;const k=bit+","+lo+","+hi;let id=unique.get(k);if(id===undefined){id=terminals+nodes.length;nodes.push([bit,lo,hi]);unique.set(k,id);}return id;}
 let layer=Uint32Array.from(base);for(const [s,values]of all){let v=values;for(let k=28;k>=20;k--){const h=v.length/2,vv=new Uint32Array(h);for(let j=0;j<h;j++)vv[j]=join(k,v[j],v[j+h]);v=vv;}layer[s]=v[0];}
 for(let k=19;k>=0;k--){const h=2**k,next=new Uint32Array(h);for(let i=0;i<h;i++)next[i]=join(k,layer[i],layer[i+h]);layer=next;}
 const root=layer[0];function unroll(w){let i=root;while(i>=terminals){const [b,l,r]=nodes[i-terminals];i=(w>>>b)&1?r:l;}return i;}
 let examined=0;for(let p=0;p<n;p++)if(!split.has(p)){if(unroll(p)!==base[p])throw Error("coarse score mismatch");examined++;}
 for(const [p,hs]of all)for(let h=0;h<512;h++){if(unroll(p+h*n)!==hs[h])throw Error("refined score mismatch");examined++;}
 return{terminals,root,nodes,examined,adaptive_leaves:base.length-split.size+extra.length};
}

async function oneAdaptiveCycle(base,entries,splits,delay,K=11,B=93,G=45){
 const mask=1048575,size=1048576,extra=new Map(entries),split=splits.map(s=>new Set(s.states)),status=new Map(),height=new Map();
 const profiles=[];for(let d=5;d<=9;d++)profiles[d]=Array.from({length:Math.ceil((G+1)/32)},()=>new Uint32Array(2**(18-d)));
 function register(w,value){for(let d=5;d<=9;d++)profiles[d][value>>>5][w&(profiles[d][0].length-1)]|=1<<(value&31);}
 for(let w=0;w<size;w++)if(!split[0].has(w))register(w,base[w]);for(const [id,value]of entries){const k=Math.floor(Math.log2(id));register(id-2**k,value);}
 function reset(x,d){let l=x>>>0,h=Math.floor(x/4294967296);for(let i=0;i<d;i++){const n=(((l<<1)|1)^(l|(l>>>1)|(h<<31)))>>>0;h=(((h<<1)|(l>>>31))^(h|(h>>>1)))>>>0;l=n;}return ((l>>>2)|(h<<30))&536870911;}
 function decode(x,w){const p=x&mask;if(!split[0].has(p))return size+p;for(let k=21;k<=w;k++){const y=x&(2**k-1);if(!split[k-20].has(y))return 2**k+y;}return -1;}
 const V=id=>id<2*size?base[id-size]:extra.get(id);
 function eligible(id){const w=Math.floor(Math.log2(id)),p=id-2**w,d=delay[p%128],value=B+V(id)-K*d;if(d<5||value<0||value>G)return false;
  const k=reset(p,d)&(profiles[d][0].length-1);return !!((profiles[d][value>>>5][k]>>>(value&31))&1);}
 let probes=0,extended=0,frames=0;
 function frame(id,parentWitness){const w=Math.floor(Math.log2(id)),p=id-2**w,goal=B+V(id)-K*delay[p%128],d=delay[p%128],next=new Map();frames++;
  function edge(v,input){if(V(v)!==goal||!eligible(v)||next.has(v))return;next.set(v,input);}
  for(let t=0;t<2**(d+2);t++){const x=p+t*2**w;const y=reset(x,d),v=decode(y,w);probes++;if(v>=0)edge(v,x);else for(let hi=0;hi<2**(29-w);hi++){
    const xx=x+hi*2**(w+d+2);edge(decode(reset(xx,d),29),xx);extended++;
  }}
  status.set(id,1);return{id,parentWitness,next:[...next],position:0};}
 const keys=[];for(let w=0;w<size;w++)if(!split[0].has(w))keys.push(size+w);for(const [id]of entries)keys.push(id);
 for(const key of keys){if(status.has(key)||!eligible(key))continue;const path=[frame(key,0)];while(path.length){
  const cur=path[path.length-1];if(cur.position===cur.next.length){status.set(cur.id,2);path.pop();continue;}
  const [y,x]=cur.next[cur.position++];if(status.get(y)===2)continue;if(status.get(y)===1){const i=path.findIndex(f=>f.id===y),loop=path.slice(i);
   const cycle=loop.map((f,j)=>{const width=Math.floor(Math.log2(f.id)),from=f.id-2**width,to=loop[(j+1)%loop.length],input=j+1===loop.length?x:loop[j+1].parentWitness;
   const nw=Math.floor(Math.log2(to.id)),d=delay[from%128];let yy=BigInt(input);for(let k=0;k<d;k++)yy=(2n*yy+1n)^(yy|(yy>>1n));yy>>=2n;
   if(Number(BigInt(input)%2n**BigInt(width))!==from||Number(yy%2n**BigInt(nw))!==to.id-2**nw||K*d+V(to.id)!==B+V(f.id))throw Error("bad cycle witness");
   return{width,from,delay:d,score:V(f.id),input,next_width:nw,next:to.id-2**nw};});
   return{frames,probes,extended,cycle,total:cycle.reduce((n,v)=>n+v.delay,0)};
  }path.push(frame(y,x));if((frames&511)===0)await new Promise(r=>setTimeout(r,0));
 }}
 return{frames,probes,extended,cycle:null};
}

async function coverStats(diagram,delay,a,b,limit){
 const L=diagram.terminals,N=L+diagram.nodes.length,lo=new Uint16Array(N),hi=new Uint16Array(N),bit=new Uint8Array(N),ls=new Uint16Array(N),rs=new Uint16Array(N);
 for(let i=0;i<L;i++)lo[i]=hi[i]=i;for(let i=L;i<N;i++){const [k,l,r]=diagram.nodes[i-L];bit[i]=k;ls[i]=l;rs[i]=r;lo[i]=Math.min(lo[l],lo[r]);hi[i]=Math.max(hi[l],hi[r]);}
 function adv(node,k,v){return node<L||bit[node]!==k?node:(v?rs[node]:ls[node]);}
 function reset(word,d){let l=word>>>0,h=Math.floor(word/4294967296);for(let i=0;i<d;i++){const n=(((l<<1)|1)^(l|(l>>>1)|(h<<31)))>>>0;h=(((h<<1)|(l>>>31))^(h|(h>>>1)))>>>0;l=n;}return((l>>>2)|(h<<30))&536870911;}
 const results=[];for(let p=0;p<128;p++){const d=delay[p];if(a*d+L-1<=b)continue;let old=diagram.root,visits=0,leaves=0,depth=0;const byDepth={};
  for(let i=0;i<7;i++)old=adv(old,i,(p>>>i)&1);
  function walk(k,p,now,next){if(++visits>limit)return false;if(a*d+hi[next]<=b+lo[now]){leaves++;depth=Math.max(depth,k);byDepth[k]=(byDepth[k]||0)+1;return true}
   if(k>=31+d)throw Error("invalid finite law at "+[d,k,p,now,next]);
   const j=k-d-2,space=2**k;for(let flag=0;flag<2;flag++){const grown=p+flag*space,follow=j<0?next:adv(next,j,(reset(grown,d)>>>j)&1);if(!walk(k+1,grown,adv(now,k,flag),follow))return false;}return true;}
  const complete=walk(7,p,old,diagram.root);results.push({pattern:p,delay:d,visits,leaves,depth,byDepth,complete});
  await new Promise(r=>setTimeout(r,0));
 }
 return results;
}

function makeAdaptiveCycle(split,cycle){
 const grouped=split.filter(z=>z.states.length).map(z=>"  | "+z.width+" => (["+z.states.join(",")+"] : List Nat).contains p");
 const intro=["import W51BlackPairDelay","","/-! A 22-edge cycle in the adaptive prefix partition. The encoded","windows realize the individual directed edges under the canonical","black-wall reset. Their 186 ticks give a sharp average of 93/11","for potentials which depend on this partition. -/","namespace W51.AdaptivePairCycle","open W51.SevenHistory W51.BlackPairDelay","","private def splits (k p : Nat) : Bool :=","  match k with",...grouped,"  | _ => false","","private def descend (x : Nat) : Nat → Nat → Nat","  | 0,k => 2^k+x%2^k","  | f+1,k =>","    let p := x%2^k","    if splits k p then descend x f (k+1) else 2^k+p","","/-- Width and contents of the first unsplit eastern prefix. -/","def key (x : Nat) : Nat := descend x 9 20","","theorem necessary_ratio (value : Nat → Int) (a b : Int)","    (law : ∀ word : Nat, word<2^40 →","      a*(delay word : Int)+value (key (east 511 word (delay word) >>> 2))≤","        b+value (key word)) : 93*a≤11*b := by", ...cycle.map((w,i)=>"  have edge"+i+" := law "+w.input+" (by decide)"),...cycle.map((w,i)=>"  change a*"+w.delay+"+value "+(2**w.next_width+w.next)+"≤b+value "+(2**w.width+w.from)+" at edge"+i),"  omega","","#print axioms key","#print axioms necessary_ratio","end W51.AdaptivePairCycle",""];return intro.join("\n");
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

export {adaptiveGraph, graphDiagram, oneAdaptiveCycle, coverStats, makeAdaptiveCycle, leanWeighted};

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const [priorPath,delayPath,out]=process.argv.slice(2);
if(!priorPath||!delayPath)throw Error("Supply strict-pair-29.json and W51BlackPairDelay.lean; optionally specify a directory for the generated Lean modules");
const prior=JSON.parse(await readFile(priorPath,"utf8"));
const splits=prior.refinements.map(level=>{const es=new Set(level.edges.map(x=>x.join(",")));return {width:level.w,states:level.groups.filter(g=>g.length>1||es.has(g[0]+","+g[0])).flat().map(Number).sort((a,b)=>a-b)};});
const t=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]),delay=Array.from({length:128},(_,i)=>Number(t>>BigInt(4*i)&15n));
const graph=await adaptiveGraph(delay,splits,5,[[152,1291],[8,67],[4,33],[20,169],[16,135],[2,17]]);
const {values,more,...search}=graph;
if(search.winner.b!==93||search.winner.a!==11||search.winner.max!==45)throw Error("unexpected optimum");
const score=graphDiagram(values,more,splits),closed=await oneAdaptiveCycle(values,more,splits,delay);
if(!closed.cycle||closed.cycle.length!==22||closed.total!==186)throw Error("cycle changed");
const families=await coverStats(score,delay,11,93,16000000);
if(families.length!==50||!families.every(x=>x.complete))throw Error("incomplete cover");
const cardinality=families.reduce((n,f)=>n+Object.entries(f.byDepth).reduce((q,[k,v])=>q+BigInt(v)*(1n<<BigInt(40-Number(k))),0n),0n);
if(cardinality!==50n*(1n<<33n))throw Error("wrong cylinder measure");
if(out){await mkdir(out,{recursive:true});await writeFile(join(out,"W51AdaptivePairCycle.lean"),makeAdaptiveCycle(splits,closed.cycle));await writeFile(join(out,"W51AdaptivePairPotential.lean"),leanWeighted(score).replaceAll("StrictPairPotential","AdaptivePairPotential").replace("A 29-cell score for strict improvement on the 17/2 moving-pair bound.","An adaptive 29-cell score for the 93/11 moving-pair bound."));}
const receipt={coefficient:[93,11],cap:45,partition_classes:score.adaptive_leaves,graph:search,score:{records:score.nodes.length,leaves:score.terminals,root:score.root,decoded:score.examined},lower_bound:closed,prefix_cover:{families,nodes:families.reduce((n,q)=>n+q.visits,0),terminal_prefixes:families.reduce((n,q)=>n+q.leaves,0),covered_high_delay_words:String(cardinality),total_40_bit_words:String(1n<<40n)},arrival:"floor((93*n+45)/11)",period_exclusion:"71*P+438 <= 115*r",arithmetic_boundary:{P:23,r:18,required:19},kernel_verified:false,physical_periodic_cycle_claimed:false,root_proved:false};
console.log(JSON.stringify(receipt,null,2));
}
