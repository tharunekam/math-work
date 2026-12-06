import {readFile} from "node:fs/promises";

async function refinedMovingPotential(width,delay,oldPotential){
 const size=2**width,mask=size-1,baseMask=(1<<18)-1;
 function advance(word,ticks){for(let t=0;t<ticks;t++)word=(((word<<1)|1)^(word|(word>>>1)))>>>0;return(word>>>2)&mask;}
 const states=[],labels=[],index=new Int32Array(size);index.fill(-1);
 for(let word=0;word<size;word++){const d=delay[word%128];if(d>=8&&delay[advance(word,d)%128]>=8){index[word]=states.length;states.push(word);labels.push(d);}}
 const all=[],tight=[],reverse=states.map(()=>[]),height=new Int32Array(states.length),remaining=new Int32Array(states.length);let comparisons=0;
 for(let i=0;i<states.length;i++){const word=states[i],d=labels[i],v=oldPotential[word&baseMask],nexts=new Set();for(let tail=0;tail<2**(d+2);tail++){const w=advance(word+size*tail,d),j=index[w];comparisons++;nexts.add(j<0?(delay[w%128]===9?-2:-1):j);}
 all.push([...nexts]);const zero=[];for(const j of nexts){const nv=j<0?(-j-1):oldPotential[states[j]&baseMask],slack=26+v-3*d-nv;if(slack<0)throw Error("Old law failed");if(slack===0){if(j<0)height[i]=Math.max(height[i],1+(j===-2?1:0));else{zero.push(j);reverse[j].push(i);}}}tight.push(zero);remaining[i]=zero.length;if(i%128===127)await new Promise(r=>setTimeout(r,0));}
 const queue=[];for(let i=0;i<states.length;i++)if(remaining[i]===0)queue.push(i);let seen=0;
 for(let k=0;k<queue.length;k++){const v=queue[k];seen++;for(const p of reverse[v]){height[p]=Math.max(height[p],height[v]+1);if(--remaining[p]===0)queue.push(p);}}
 if(seen!==states.length)throw Error("Critical cycle remained");
 let scale=1,maximumHeight=1;
 for(let i=0;i<states.length;i++){const old=oldPotential[states[i]&baseMask],h=height[i];maximumHeight=Math.max(maximumHeight,h);scale=Math.max(scale,Math.ceil((h+1)/(5-old)));for(const j of all[i]){const nv=j<0?(-j-1):oldPotential[states[j]&baseMask],nh=j<0?(j===-2?1:0):height[j],slack=26+old-3*labels[i]-nv;if(slack===0){if(h<=nh)throw Error("Height failed");}else scale=Math.max(scale,Math.ceil((nh-h+1)/slack));}}
 const values=new Int32Array(size);let maxValue=0;
 for(let word=0;word<size;word++){const i=index[word],h=i<0?(delay[word%128]===9?1:0):height[i];values[word]=scale*oldPotential[word&baseMask]+h;maxValue=Math.max(maxValue,values[word]);}
 if(maxValue>5*scale-1)throw Error("Low delay slack failed");
 for(let i=0;i<states.length;i++)for(const j of all[i]){const target=j<0?(j===-2?scale+1:0):values[states[j]];if(3*scale*labels[i]+target>26*scale-1+values[states[i]])throw Error("Refined law failed");}
 return{raw_potential:Array.from(values),graph:{states,labels,edges:all,height:Array.from(height),scale},summary:{width,vertices:states.length,edges:all.reduce((n,x)=>n+x.length,0),enumerated_transitions:comparisons,critical_edges:tight.reduce((n,x)=>n+x.length,0),critical_graph_acyclic:true,longest_critical_path:maximumHeight,scale,coefficient:[26*scale-1,3*scale],maximum_potential:maxValue,lower_delay_slack:5*scale-1-maxValue,kernel_verified:false,physical_translation_verified:false,root_proved:false}};
}

function stratifiedCoefficientPaths(potential,rows,delay){
 const histogram={},width=20,mask=(1<<width)-1;
 for(let index=0;index<potential.length;index++){const v=Math.floor(potential[index]/3);histogram[v]=(histogram[v]??0)+1;}
 let example=null,maximumSlack=-Infinity;
 for(let i=0;i<rows.states.length;i++){const state=rows.states[i],d=rows.labels[i],left=Math.floor(potential[state]/3);for(const j of rows.edges[i]){const next=j<0?(j===-2?4:0):Math.floor(potential[rows.states[j]]/3);const excess=11*d+next-95-left;if(excess>maximumSlack)maximumSlack=excess;if(excess>0)throw Error("Refined law mismatch");}}
 const nodes=[],unique=new Map();let layer=Array.from(potential,x=>Math.floor(x/3));
 for(let variable=width-1;variable>=0;variable--){const half=layer.length/2,next=[];for(let i=0;i<half;i++){const lo=layer[i],hi=layer[i+half];if(lo===hi){next.push(lo);continue;}const key=variable+","+lo+","+hi;let n=unique.get(key);if(n===undefined){n=19+nodes.length;nodes.push({variable,lo,hi});unique.set(key,n);}next.push(n);}layer=next;}
 const root=layer[0];for(let word=0;word<=mask;word++){let n=root;while(n>=19){const item=nodes[n-19];n=((word>>>item.variable)&1)?item.hi:item.lo;}if(n!==Math.floor(potential[word]/3))throw Error("Reduced diagram disagreement");}
 return{width,maximum_excess:maximumSlack,coefficient:[95,11],values:histogram,decision_diagram:{nodes,root},all_initial_scores_compared:2**width,kernel_verified:false};
}

async function validateRefinedPotential(delay,rawPotential){
 const width=20,size=2**width,values=rawPotential.map(v=>Math.floor(v/3));let words=0,comparisons=0;
 let maximum=0;for(const v of values)maximum=Math.max(maximum,v);
 if(maximum!==18)throw Error("Refined potential bound");
 const modulus=BigInt(size);
 for(let word=0;word<size;word++){
   const d=delay[word%128];if(d<8)continue;words++;
   const bound=95+values[word]-11*d,base=BigInt(word);
   for(let tail=0;tail<2**(d+2);tail++){
     let row=base+modulus*BigInt(tail);
     for(let t=0;t<d;t++)row=(2n*row+1n)^(row|(row/2n));
     const next=Number((row/4n)%modulus);
     if(values[next]>bound)throw Error("Refined integer counterexample "+word+","+tail);
     comparisons++;
   }
   if(words%128===0){await new Promise(r=>setTimeout(r,0));}
 }
 return{width,high_words:words,integer_transition_comparisons:comparisons,coefficient:[95,11],potential_bound:18,low_delay_maximum:7,low_delay_slack:95-11*7-18,all_passed:true,kernel_verified:false,physical_translation_verified:false,root_proved:false};
}

const [oldPath,delayPath]=process.argv.slice(2);
if (!oldPath || !delayPath) throw Error("Use the original potential receipt and W51BlackPairDelay.lean as inputs.");
const old=JSON.parse(await readFile(oldPath,"utf8"));
const delaySource=await readFile(delayPath,"utf8");
const table=BigInt(delaySource.match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number((table>>BigInt(4*i))&15n));
const previous=Array.from({length:2**18},(_,w)=>{
  let r=old.decision_diagram.root;
  while(r>=5){const n=old.decision_diagram.nodes[r-5];r=(w>>>n.variable)&1?n.hi:n.lo;}
  return r;
});
const refined=await refinedMovingPotential(20,delay,previous);
const encoded=stratifiedCoefficientPaths(refined.raw_potential,refined.graph,delay);
const integer=await validateRefinedPotential(delay,refined.raw_potential);
console.log(JSON.stringify({construction:refined.summary,encoding:encoded,integer},null,2));
