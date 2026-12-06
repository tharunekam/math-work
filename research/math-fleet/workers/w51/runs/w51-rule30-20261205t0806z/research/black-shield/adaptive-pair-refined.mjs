import {readFile,writeFile,mkdir} from "node:fs/promises";
import {join} from "node:path";
import {adaptiveGraph,graphDiagram,oneAdaptiveCycle,coverStats,makeAdaptiveCycle,leanWeighted} from "./adaptive-pair-29.mjs";

const [priorPath,liftPath,delayPath,out]=process.argv.slice(2);
if(!priorPath||!liftPath||!delayPath)throw Error("Supply strict-pair-29.json, adaptive-critical-lift.json, W51BlackPairDelay.lean, and optionally an output directory.");
const [old,lift,lean]=await Promise.all([readFile(priorPath,"utf8"),readFile(liftPath,"utf8"),readFile(delayPath,"utf8")]);
const prior=JSON.parse(old), critical=JSON.parse(lift);
const splits=prior.refinements.map(level=>{
 const loops=new Set(level.edges.filter(([a,b])=>a===b).map(([a])=>a));
 return {width:level.w,states:level.groups.filter(g=>g.length>1||loops.has(g[0])).flat().map(Number)};
});
if(critical.graph.cyclic.length!==1)throw Error("Unexpected critical components");
const ids=[...new Set(critical.graph.cyclic[0].links.flat())];
if(ids.length!==37)throw Error("Wrong size of critical component");
for(const id of ids){
 const width=Math.floor(Math.log2(id)),word=id-2**width;
 if(width>=29||splits[width-20].states.includes(word))throw Error("Invalid subdivision");
 splits[width-20].states.push(word);
}
for(const level of splits)level.states.sort((a,b)=>a-b);
const table=BigInt(lean.match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number((table>>BigInt(4*i))&15n));
const {values,more,...search}=await adaptiveGraph(delay,splits,5,[[11,93],[20,169],[9,76],[16,135],[7,59],[5,42],[2,17]]);
if(search.winner.a!==20||search.winner.b!==169||search.winner.max!==82)throw Error("Changed optimum");
const diagram=graphDiagram(values,more,splits);
const closed=await oneAdaptiveCycle(values,more,splits,delay,20,169,82);
if(closed.cycle?.length!==20||closed.total!==169)throw Error("Missing matching cycle");
const families=await coverStats(diagram,delay,20,169,16000000);
if(families.length!==50||!families.every(f=>f.complete))throw Error("Incomplete direct cover");
const covered=families.reduce((n,f)=>n+Object.entries(f.byDepth).reduce((v,[k,h])=>v+BigInt(h)*(1n<<BigInt(40-Number(k))),0n),0n);
if(covered!==50n*(1n<<33n))throw Error("Wrong cylinder measure");
const cycle=makeAdaptiveCycle(splits,closed.cycle).replaceAll("AdaptivePairCycle","RefinedPairCycle")
 .replace("22-edge","20-edge").replace("186 ticks","169 ticks").replace("93/11","169/20").replace("93*a≤11*b","169*a≤20*b");
const pot=leanWeighted(diagram).replaceAll("StrictPairPotential","RefinedPairPotential")
 .replace("A 29-cell score for strict improvement on the 17/2 moving-pair bound.","A 29-cell adaptive score for the 169/20 moving-pair bound.");
if(out){await mkdir(out,{recursive:true});await Promise.all([writeFile(join(out,"W51RefinedPairCycle.lean"),cycle),writeFile(join(out,"W51RefinedPairPotential.lean"),pot)]);}
const receipt={coefficient:[169,20],cap:82,previous:[93,11],additional_critical_subdivisions:37,partition_classes:diagram.adaptive_leaves,graph:search,score:{records:diagram.nodes.length,leaves:diagram.terminals,root:diagram.root,decoded:diagram.examined},lower_bound:closed,prefix_cover:{families,nodes:families.reduce((n,f)=>n+f.visits,0),terminal_prefixes:families.reduce((n,f)=>n+f.leaves,0),covered_high_delay_words:String(covered),total_40_bit_words:String(1n<<40n)},arrival:"floor((169*n+82)/20)",period_exclusion:"129*P+796 <= 209*r",arithmetic_boundary:{P:23,r:18,required:19},kernel_verified:false,physical_periodic_cycle_claimed:false,root_proved:false};
console.log(JSON.stringify(receipt,null,2));
