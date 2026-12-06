import {readFile,writeFile,mkdir} from "node:fs/promises";
import {join} from "node:path";

function emitRefinedBanks(diagram,delay,limit,limitCoefficient,stepCoefficient){
 const L=diagram.terminals,N=L+diagram.nodes.length,lo=new Uint16Array(N),hi=new Uint16Array(N),key=new Uint8Array(N),left=new Uint16Array(N),right=new Uint16Array(N);
 for(let i=0;i<L;i++)lo[i]=hi[i]=i;
 for(let i=L;i<N;i++){const [k,l,r]=diagram.nodes[i-L];key[i]=k;left[i]=l;right[i]=r;lo[i]=Math.min(lo[l],lo[r]);hi[i]=Math.max(hi[l],hi[r]);}
 function advance(n,k,b){return n>=L&&key[n]===k?(b?right[n]:left[n]):n;}
 function reset(x,d){let lo=x>>>0,hi=Math.floor(x/4294967296);for(let i=0;i<d;i++){const n=(((lo<<1)|1)^(lo|(lo>>>1)|(hi<<31)))>>>0;hi=(((hi<<1)|(lo>>>31))^(hi|(hi>>>1)))>>>0;lo=n;}return((lo>>>2)|(hi<<30))&536870911;}
 const sources=[],stats=[];
 for(let pattern=0;pattern<128;pattern++){
  const d=delay[pattern];if(stepCoefficient*d+L-1<=limitCoefficient)continue;const end=31+d;
  let initial=diagram.root;for(let j=0;j<7;j++)initial=advance(initial,j,(pattern>>>j)&1);
  function build(k,p,old,next){const n={k,p,old,next,leaves:1};
   if(stepCoefficient*d+hi[next]<=limitCoefficient+lo[old])return n;
   if(k===end)throw Error("unclosed terminal leaf");
   function child(bit){const v=p+bit*2**k,j=k-d-2;return build(k+1,v,advance(old,k,bit),j<0?next:advance(next,j,(reset(v,d)>>>j)&1));}
   const a=child(0),b=child(1);n.leaves=a.leaves+b.leaves;if(n.leaves>limit)n.children=[a,b];return n;
  }
  const root=build(7,pattern,initial,diagram.root),name="W51RefinedFamily"+String(pattern).padStart(3,"0"),lines=["import W51RefinedPrefix","","namespace W51.RefinedFamilies","open W51.WeightedPrefix W51.RefinedPrefix","","set_option maxRecDepth 100000","set_option maxHeartbeats 0",""];let pieces=0,joins=0,maxSize=0;
  function emit(n){const f=end-n.k,sig="tree model "+[d,f,n.k,n.p,n.old,n.next].join(" ")+"=true";
   if(!n.children){const id="leaf"+pattern+"_"+pieces++;maxSize=Math.max(maxSize,n.leaves);lines.push("private theorem "+id+" : "+sig+" := by decide +kernel");return id;}
   const a=emit(n.children[0]),b=emit(n.children[1]),id="join"+pattern+"_"+joins++;
   lines.push("private theorem "+id+" : "+sig+" :=","  merge model (d := "+d+") (f := "+(f-1)+") (k := "+n.k+") (p := "+n.p+") (old := "+n.old+") (next := "+n.next+") "+a+" "+b);return id;}
  const result=emit(root);lines.push("","theorem pattern"+pattern+" : W51.RefinedPrefix.family "+pattern+"=true := "+result,"","#print axioms pattern"+pattern,"end W51.RefinedFamilies","");
  if(joins+1!==pieces||maxSize>limit)throw Error("unbalanced proof manifest");
  stats.push({pattern,delay:d,leaves:root.leaves,pieces,joins,maxLeaves:maxSize,module:name});sources.push({name,source:lines.join("\n")});
 }
 return{stats,sources};
}

function emitRefinedJoin(stats){const seeds=stats.map(x=>x.pattern),ls=stats.map(x=>"import "+x.module);ls.push("","namespace W51.RefinedComplete","open W51.SevenHistory W51.BlackWave W51.BlackPairDelay","","private theorem selection : ∀ p : Fin 128, 4<delay p.val →","    "+seeds.map(x=>"p.val="+x).join(" ∨ ")+" := by decide +kernel","","theorem families (p : Fin 128) (heavy : 4<delay p.val) : W51.RefinedPrefix.family p.val=true := by","  have classified := selection p heavy","  rcases classified with "+seeds.map(()=>"h").join(" | "),...seeds.map(x=>"  · exact h.symm ▸ W51.RefinedFamilies.pattern"+x),"","theorem law : W51.RefinedPairTransfer.FiniteLaw :=","  W51.RefinedPrefix.law_of_families families","","theorem deadline (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)","    (wall : ∀ t, A≤t → s t c=true) (n : Nat) :","    W51.MovingPairGrowth.arrival s A c n≤A+(169*n+82)/20 :=","  W51.RefinedPairTransfer.deadline law s update A c wall n","","theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))","    (update : Evolves s) (T A P r : Nat) (onset : T≤A)","    (periodic : ∀ t,T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)","    (proper : r<P) (fraction : 129*P+796≤209*r) : False :=","  W51.RefinedPairTransfer.excludes law s start update T A P r onset periodic run proper fraction","","#print axioms families","#print axioms law","#print axioms deadline","#print axioms excludes","end W51.RefinedComplete","");return ls.join("\n");}

const [scorePath,delayPath,outPath]=process.argv.slice(2);
if(!scorePath||!delayPath||!outPath)throw Error("Supply W51RefinedPairPotential.lean, W51BlackPairDelay.lean and output directory");
const packed=BigInt((await readFile(scorePath,"utf8")).match(/private def nodes : Nat := (0x[0-9a-f]+)/)[1]);
const delayBits=BigInt((await readFile(delayPath,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(delayBits>>BigInt(4*i)&15n));
const nodes=Array.from({length:10494},(_,i)=>{const r=packed>>BigInt(33*i);return[Number(r&31n),Number(r>>5n&16383n),Number(r>>19n&16383n)];});
const output=emitRefinedBanks({terminals:83,root:10576,nodes},delay,1024,169,20);
const stats=output.stats;
if(stats.length!==50||stats.reduce((n,z)=>n+z.leaves,0)!==1711092)throw Error("bank manifest mismatch");
output.sources.push({name:"W51RefinedComplete",source:emitRefinedJoin(stats)});
await mkdir(outPath,{recursive:true});
for(const f of output.sources)await writeFile(join(outPath,f.name+".lean"),f.source);
console.log(JSON.stringify(stats,null,2));
