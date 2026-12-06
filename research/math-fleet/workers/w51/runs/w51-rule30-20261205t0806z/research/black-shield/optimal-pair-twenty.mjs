import {readFile} from "node:fs/promises";

async function analyze(width,delay,minimumDelay){
 const size=2**width, mask=size-1;
 function advance(w,d){for(let i=0;i<d;i++)w=(((w<<1)|1)^(w|(w>>>1)))>>>0;return (w>>>2)&mask;}
 const states=[],labels=[],index=new Int32Array(size);index.fill(-1);
 for(let w=0;w<size;w++){const d=delay[w%128];if(d>=minimumDelay&&delay[advance(w,d)%128]>=minimumDelay){index[w]=states.length;states.push(w);labels.push(d);}}
 const edges=[],offset=[0];let numericallyChecked=0;
 for(let i=0;i<states.length;i++){
   const w=states[i],d=labels[i],nexts=new Set();
   for(let tail=0;tail<2**(d+2);tail++){const v=advance(w+size*tail,d),j=index[v];nexts.add(j<0?(delay[v%128]===9?-2:-1):j);numericallyChecked++;}
   edges.push(...nexts);offset.push(edges.length);
   if(i%512===511)await new Promise(r=>setTimeout(r,0));
 }
 function solve(a,b){
   const cap=b-(minimumDelay-1)*a,v=new Int32Array(states.length);let passes=0,maximum=0;
   for(;;){let changed=0;passes++;
     for(let i=0;i<states.length;i++){
       let next=0;
       for(let j=offset[i];j<offset[i+1];j++){const n=edges[j];next=Math.max(next,n<0?(n===-2?9*a-b:0):v[n]);}
       const score=next+a*labels[i]-b;
       if(score>v[i]){v[i]=score;maximum=Math.max(maximum,score);changed++;if(maximum>cap)return {ok:false,passes,maximum,cap};}
     }
     if(!changed)return {ok:true,passes,maximum,cap,values:v};
   }
 }
 const a=2,b=17,res=solve(a,b);if(!res.ok||res.maximum!==6)throw Error("coefficient failed");
 const full=new Uint8Array(size);for(let w=0;w<size;w++){const i=index[w];full[w]=i>=0?res.values[i]:delay[w%128]===9?1:0;}
 let maxExcess=-1e9;for(let i=0;i<states.length;i++)for(let k=offset[i];k<offset[i+1];k++){
   const j=edges[k],v=j<0?(j===-2?1:0):full[states[j]],excess=a*labels[i]+v-b-full[states[i]];
   if(excess>0)throw Error("transition error");maxExcess=Math.max(maxExcess,excess);
 }
 let layer=new Uint32Array(full),nodes=[],root=0;
 for(let bit=width-1;bit>=0;bit--){const half=layer.length/2,next=new Uint32Array(half),unique=new Map();
   for(let i=0;i<half;i++){const lo=layer[i],hi=layer[i+half];if(lo===hi){next[i]=lo;continue;}
     const k=lo*1048576+hi;let id=unique.get(k);
     if(id===undefined){id=7+nodes.length;unique.set(k,id);nodes.push({variable:bit,lo,hi});}next[i]=id;
   }layer=next;
 }
 root=layer[0];let histogram=Array(7).fill(0);
 for(let w=0;w<size;w++){let n=root;while(n>=7){const q=nodes[n-7];n=(w>>>q.variable)&1?q.hi:q.lo;}if(n!==full[w])throw Error("diagram mismatch");histogram[n]++;}
 return{width,minimumDelay,coefficient:[17,2],range:[0,6],vertices:states.length,edges:edges.length,graph_comparisons:numericallyChecked,
   relaxation_passes:res.passes,maxExcess,histogram,decision_diagram:{nodes,root},all_initial_scores_compared:size};
}

async function critical(data,delay){
 const size=2**20,mask=size-1;
 const {root,nodes}=data.decision_diagram;
 const score=new Uint8Array(size),active=new Uint8Array(size),flag=new Uint8Array(size),height=new Uint16Array(size);
 const profiles={6:new Uint32Array(4096),7:new Uint32Array(2048),8:new Uint32Array(1024),9:new Uint32Array(512)};
 for(let w=0;w<size;w++){let n=root;while(n>=7){const a=nodes[n-7];n=(w>>>a.variable)&1?a.hi:a.lo;}score[w]=n;for(let d=6;d<=9;d++)profiles[d][w&(profiles[d].length-1)]|=1<<n;}
 function next(w,d){for(let k=0;k<d;k++)w=(((w<<1)|1)^(w|(w>>>1)))>>>0;return(w>>>2)&mask;}
 let possible=0,comparisons=0,edges=0,finished=0,maxDepth=0;
 for(let w=0;w<size;w++){const d=delay[w%128],target=17+score[w]-2*d;if(d>=6&&target>=0&&target<=6&&(profiles[d][next(w,d)&(profiles[d].length-1)]&(1<<target))){active[w]=1;possible++;}}
 function frame(w,tailFromParent){
    const d=delay[w%128],target=17+score[w]-2*d,entries=new Map();
    flag[w]=1;
    for(let tail=0;tail<2**(d+2);tail++){const u=next(w+size*tail,d);comparisons++;
      if(score[u]!==target)continue;if(!active[u])height[w]=1;else if(!entries.has(u))entries.set(u,tail);
    }
    edges+=entries.size;
    return {w,tailFromParent,entries:[...entries],position:0};
 }
 for(let w=0;w<size;w++){
    if(!active[w]||flag[w])continue;
    const stack=[frame(w,null)];
    while(stack.length){
       const f=stack[stack.length-1];
       if(f.position===f.entries.length){
         flag[f.w]=2;finished++;maxDepth=Math.max(maxDepth,height[f.w]);stack.pop();
         if(stack.length){const p=stack[stack.length-1].w;height[p]=Math.max(height[p],height[f.w]+1);}
         continue;
       }
       const [u,tail]=f.entries[f.position++];
       if(flag[u]===2){height[f.w]=Math.max(height[f.w],1+height[u]);continue;}
       if(flag[u]===1){
          const k=stack.findIndex(v=>v.w===u),cycle=stack.slice(k).map((v,i,frames)=>{
             const nextFrame=frames[(i+1)%frames.length],edgeTail=i===frames.length-1?tail:nextFrame.tailFromParent;
             if(next(v.w+size*edgeTail,delay[v.w%128])!==nextFrame.w)throw Error("invalid edge");
             return{word:v.w,delay:delay[v.w%128],score:score[v.w],tail:edgeTail,next:nextFrame.w};
          });
          return{possible,comparisons,edges,finished,complete_scan:false,cycle,cycle_time:cycle.reduce((n,v)=>n+v.delay,0)};
       }
       stack.push(frame(u,tail));
    }
    if(w%512===0)await new Promise(r=>setTimeout(r,0));
 }
 return{possible,comparisons,edges,finished,maxDepth,complete_scan:true,cycle:[]};
}

async function unboundedAudit(data,delay){
 const size=2**20,modulus=BigInt(size),score=new Uint8Array(size);
 const {root,nodes}=data.decision_diagram;
 for(let i=0;i<size;i++){
   let node=root;while(node>=7){const item=nodes[node-7];node=((i>>>item.variable)&1)?item.hi:item.lo;}
   score[i]=node;
 }
 const perDelay=Array(10).fill(0),maxExcess=Array(10).fill(null);
 let words=0;
 for(let word=0;word<size;word++){
    const d=delay[word%128];if(d<6)continue;
    const bound=17+score[word]-2*d,start=BigInt(word),count=2**(d+2);
    let row=start;
    for(let i=0;i<count;i++,row+=modulus){
      let x=row;
      for(let k=0;k<d;k++)x=(2n*x+1n)^(x|(x/2n));
      const got=score[Number((x/4n)%modulus)],excess=got-bound;
      if(excess>0)throw Error("unbounded transition mismatch at "+word+","+i);
      maxExcess[d]=maxExcess[d]===null?excess:Math.max(maxExcess[d],excess);
    }
    perDelay[d]+=count;words++;
    if(words%256===0)await new Promise(r=>setTimeout(r,0));
 }
 const checked=perDelay.reduce((a,b)=>a+b,0);if(checked!==234881024)throw Error("wrong coverage");
 return{words,perDelay,maxExcess,checked,low_delay_maximum:5,low_delay_excess:2*5+6-17,
   method:"unbounded BigInt Rule 30 recurrence; all exterior completions"};
}

function checkArrivalArithmetic(){
 function budget(j){return Math.floor((13*j+10)/2);}
 let largestMargin=-Infinity,example=null,total=0,readiness=0;
 for(let d=1; d<=4096; d++){
   const j=Math.floor((d+3)/4);
   for(let r=0;r<=budget(j)+3;r++){
     const P=d+r,margin=21*r-13*P;
     if(budget(j)>r&&margin>largestMargin){largestMargin=margin;example={P,r,d,j,needed:budget(j)};}
     if(margin>=72&&budget(j)>r)throw Error("bad sufficient constant");
     total++;
   }
 }
 for(let j=1;j<=1000;j++)for(let k=0;k<j;k++){
    if(Math.floor((17*(k+1)+6)/2)>budget(j)+2*k)throw Error("insufficient readiness");readiness++;
 }
 if(largestMargin!==71||example.P!==22||example.r!==17)throw Error("missing tight obstruction");
 return{sufficient:"13 P + 72 <= 21 r",budget:"floor((13 j+10)/2)",largest_failing_margin:largestMargin,example,total,readiness};
}

const [delaySource]=process.argv.slice(2);
if(!delaySource)throw Error("Supply the source of W51BlackPairDelay.lean");
const source=await readFile(delaySource,"utf8");
const packed=BigInt(source.match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number((packed>>BigInt(4*i))&15n));
const table=await analyze(20,delay,6);
const lower=await critical(table,delay);
const audit=await unboundedAudit(table,delay);
console.log(JSON.stringify({table,lower,audit,arithmetic:checkArrivalArithmetic()},null,2));
