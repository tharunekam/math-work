
function edgeHistograms() {
  const result=[],counts=Array(6).fill(0);
  function generate(d,n,f){
    if(d===6){if(n===0&&f===0)result.push(counts.slice());return;}
    const fork=d*(d-1)/2;
    for(let j=0;j<=n&&j*fork<=f;j++){counts[d]=j;generate(d+1,n-j,f-j*fork);}
  }
  generate(1,12,84);
  return result;
}
function incomingSignatures(hist,d) {
  const result=[],input=Array(6).fill(0);
  function visit(source,inDegree,weight){
    if(source===6){
      const twiceHole=24-d*(d-1)/2-weight;
      if(twiceHole<0||twiceHole>4||twiceHole%2!==0)return;
      const h=twiceHole/2;
      if(inDegree<Math.min(4,11-d-2*h))return;
      result.push({d,h,input:input.slice(),incoming:inDegree,blank:11-d-inDegree});
      return;
    }
    const capacity=Math.min(hist[source]-Number(source===d),11-d-inDegree);
    for(let n=0;n<=capacity&&weight+n*(source-1)<=24-d*(d-1)/2;n++){
      input[source]=n;visit(source+1,inDegree+n,weight+n*(source-1));
    }
  }
  visit(1,0,0);return result;
}
function pairDomain(a,b,ab,ba,hist) {
  if(ab&&ba)return [];
  let lo=0,hi=0;
  for(let d=1;d<=5;d++){
    const count=hist[d]-Number(a.d===d)-Number(b.d===d);
    const m=a.input[d]-Number(ba&&b.d===d),n=b.input[d]-Number(ab&&a.d===d);
    if(m<0||n<0||m>count||n>count)return [];
    lo+=Math.max(0,m+n-count);hi+=Math.min(m,n);
  }
  const same=Number(ab)+Number(ba)===0,c=Number(ab)*(a.d-1)+Number(ba)*(b.d-1);
  const answer=[];
  for(let overlap=0;overlap<=Math.min(a.h,b.h);overlap++){
    const tenH=6-a.h-b.h+overlap;if(tenH<0||tenH>6)continue;
    let maxQ=Math.min(6,[4,5,6,7,8,6,7][tenH],3+tenH);
    if(a.h===3)maxQ=Math.min(maxQ,7-b.h+overlap);
    if(b.h===3)maxQ=Math.min(maxQ,7-a.h+overlap);
    for(let delta=6-maxQ;delta<=4;delta++){
       const q=6-delta,common=4+delta-2*overlap-c;
       if(common<lo||common>hi)continue;
       // Replacing b with a clone of a, and conversely.
       if(a.d-ab-(a.blank-Number(same))>q||b.d-ba-(b.blank-Number(same))>q)continue;
       if(3*(a.d-ab)-4*(a.blank-Number(same))>3*q-overlap-b.h+a.h)continue;
       if(3*(b.d-ba)-4*(b.blank-Number(same))>3*q-overlap-a.h+b.h)continue;
       answer.push({ab,ba,overlap,delta,common});
    }
  }
  return answer;
}

function balancedSignatures(hist,accept) {
 const all=[],byD=Array.from({length:6},()=>[]);
 for(let d=1;d<=5;d++)if(hist[d])for(const s of incomingSignatures(hist,d)){
   s.id=all.length;byD[d].push(s);all.push(s);
 }
 const pair=all.map(a=>all.map(b=>{
   const options=[];
   for(const [ab,ba] of [[0,0],[1,0],[0,1]])options.push(...pairDomain(a,b,ab,ba,hist));
   if(!options.length)return null;
   return {minD:Math.min(...options.map(x=>x.delta)),minH:Math.min(...options.map(x=>x.overlap)),loIn:options.every(x=>x.ba)?1:0,hiIn:options.some(x=>x.ba)?1:0,loOut:options.every(x=>x.ab)?1:0,hiOut:options.some(x=>x.ab)?1:0};
 }));
 const groups=hist.map((size,d)=>({d,size,options:byD[d]})).filter(g=>g.size);
 groups.sort((g,k)=>g.options.length-k.options.length||g.size-k.size||g.d-k.d);
 const queue=groups.flatMap(g=>Array(g.size).fill(g)),used=Array(6).fill(0),flow=Array.from({length:6},()=>Array(6).fill(0));
 const selected=[],degreeCounts=Array(6).fill(0),results={nodes:0,balanced:0},target=hist.map((v,d)=>v*d);
 function consistent(past){
   let capD=0,capH=0,neededOut=0,canOut=11;
   const neededIn=Array(6).fill(0),canIn=hist.slice();canIn[past.d]--;
   for(const other of selected)if(other!==null){
     const v=pair[past.id][other.id];if(!v)return false;
     capD+=v.minD;capH+=v.minH;neededOut+=v.loOut;canOut-=1-v.hiOut;
     const d=other.d;neededIn[d]+=v.loIn;canIn[d]-=1-v.hiIn;
   }
   if(capD>4||capH>2*past.h||neededOut>past.d||canOut<past.d)return false;
   return past.input.every((v,d)=>v>=neededIn[d]&&v<=canIn[d]);
 }
 function dfs(i,next){
   results.nodes++;
   if(i===12){if(used.every((k,d)=>k===target[d])){results.balanced++;accept(selected.slice(),pair);}return;}
   const {d,options}=queue[i];
   for(let j=next;j<options.length;j++){const candidate=options[j];
     let ok=true;
     for(let a=1;a<=5;a++){const value=candidate.input[a];
       if(used[a]+value>target[a]){ok=false;break;}
       const bound=a===d?hist[a]*(hist[a]-1)/2:hist[a]*hist[d];
       const sum=flow[a][d]+value+(a===d?0:flow[d][a]);if(sum>bound){ok=false;break;}
     }
     if(!ok||!consistent(candidate))continue;
     selected.push(candidate);degreeCounts[d]++;
     for(let k=0;k<i;k++){const old=selected[k];selected[k]=null;ok=consistent(old);selected[k]=old;if(!ok)break;}
     if(ok){for(let a=1;a<=5;a++){used[a]+=candidate.input[a];flow[a][d]+=candidate.input[a];}
       dfs(i+1,i<11&&queue[i+1]===queue[i]?j:0);
       for(let a=1;a<=5;a++){used[a]-=candidate.input[a];flow[a][d]-=candidate.input[a];}
     }
     selected.pop();degreeCounts[d]--;
   }
 }
 dfs(0,0);return results;
}

function makeRowSieve(hist) {
 const sigId=new Map(),masksByType=new Map(),cached=new Map(),path=[];
 function id(s){const key=[s.d,s.h,...s.input].join(':');if(!sigId.has(key))sigId.set(key,sigId.size);return sigId.get(key);}
 function opts(a,b){
   const k=id(a)*4096+id(b);if(cached.has(k))return cached.get(k);
   const options=[];for(const [ab,ba] of [[0,0],[1,0],[0,1]])for(const p of pairDomain(a,b,ab,ba,hist)){
     
       const blank=!(ab||ba);
       // A normalized one-destination row maximizes the squared indegree sum.
       // The normalization is applied in a separate search once the target is fixed.
       const load=ab?2*p.overlap:blank?Math.max(0,p.overlap-Math.floor(3*a.d/7)):0;
       const code=(ab<<6)+(p.overlap<<3)+p.delta, value=code+(ba<<9)+(load<<13);
     if(!options.includes(value))options.push(value);
   }
   cached.set(k,options);return options;
 }
 function possible(a,others){
   const D=a.d,H=2*a.h;let current=[0];
   for(let d=1;d<=5;d++){
     const group=others.filter(x=>x.d===d);let limit=a.input[d];if(!group.length)continue;
     let temp=new Set(current);
     for(let j=0;j<group.length;j++){
       const next=new Set(),o=opts(a,group[j]);
       for(const state of temp)for(const v of o){
         const delt=(state&7)+(v&7),holes=(state>>3&7)+(v>>3&7),out=(state>>6&7)+(v>>6&7),inc=(state>>9&15)+(v>>9&15),load=(state>>13)+(v>>13);
         if(load>H||delt>4||holes>H||out>D||inc>limit||inc+group.length-j-1<limit)continue;
         next.add((load<<13)+(inc<<9)+(out<<6)+(holes<<3)+delt);
       }
       if(!next.size)return false;temp=next;
     }
     current=Array.from(temp,s=>(s&511)+(s>>13<<13));
   }
   return current.some(s=>(s&511)===(D<<6)+(H<<3)+4);
 }
 const seen=new Map();
 return function sieve(sig){
   for(let i=0;i<sig.length;i++){
     if(i&&sig[i]===sig[i-1])continue;
     const others=sig.filter((_,j)=>j!==i),row=sig[i];
     const labels=others.map(id);labels.sort((a,b)=>a-b);
     const key=id(row)+';'+labels.join(',');
     let ok=seen.get(key);if(ok===undefined){ok=possible(row,others);if(seen.size>40000)seen.clear();seen.set(key,ok);}
     if(!ok)return false;
   }return true;
 };
}

function completeHoles(signatures,inMasks,hist){
 const N=12,vertices=Array.from({length:N},(_,i)=>i),h=signatures.map(s=>s.h),out=vertices.map(i=>vertices.reduce((m,j)=>m|(((inMasks[j]>>i)&1)<<j),0));
 const pairId=Array.from({length:N},()=>Array(N).fill(-1)),sets=[],covered=[],count=Array(N).fill(0),pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 for(let i=0;i<N;i++){
   if(pc(out[i])!==signatures[i].d)return null;
   for(let j=0;j<i;j++){
     const allowed=pairDomain(signatures[i],signatures[j],(out[i]>>j)&1,(out[j]>>i)&1,hist)
       .filter(p=>p.common===pc(inMasks[i]&inMasks[j])).map(p=>p.overlap);
     if(!allowed.length)return null;
     const k=sets.length;sets.push(new Set(allowed));pairId[i][j]=pairId[j][i]=k;covered.push(0);
   }
 }
 const noFork=m=>vertices.every(i=>!(m>>i&1)||pc(out[i]&m)<2);
 const triples=[],quad=[],selected=[];
 for(let m=0;m<4096;m++){
   if(pc(m)===3&&noFork(m)){const v=vertices.filter(i=>(m>>i)&1);if(v.every(i=>h[i]>0)){
     const p=[pairId[v[0]][v[1]],pairId[v[0]][v[2]],pairId[v[1]][v[2]]];
     if(p.every(k=>Math.max(...sets[k])>0))triples.push({mask:m,v,p});
   }}
   if(pc(m)===4&&noFork(m))quad.push(m);
 }
 const seen=new Set();
 function choose(){
   const key=selected.map(i=>triples[i].mask).sort((a,b)=>a-b).join(',');
   if(seen.has(key))return null;seen.add(key);const chosen=new Set(selected);
   if(selected.length===6){
     if(count.some((v,i)=>v!==h[i])||covered.some((v,i)=>!sets[i].has(v))||quad.some(m=>!selected.some(j=>(m&triples[j].mask)===triples[j].mask)))return null;
     return {rows:out.slice(),holes:selected.map(j=>triples[j].mask),ordinary:130};
   }
   const usable=[];for(let i=0;i<triples.length;i++)if(!chosen.has(i)){const t=triples[i];if(t.v.every(j=>count[j]<h[j])&&t.p.every(j=>covered[j]<Math.max(...sets[j])))usable.push(i);}
   let alternatives=null;
   function force(candidates){if(alternatives===null||candidates.length<alternatives.length)alternatives=candidates;}
   for(const m of quad)if(!selected.some(j=>(m&triples[j].mask)===triples[j].mask))force(usable.filter(j=>(m&triples[j].mask)===triples[j].mask));
   for(let i=0;i<N;i++)if(count[i]<h[i])force(usable.filter(j=>triples[j].v.includes(i)));
   for(let k=0;k<sets.length;k++)if(!sets[k].has(covered[k]))force(usable.filter(j=>triples[j].p.includes(k)));
   for(const j of alternatives||[]){const t=triples[j];selected.push(j);for(const k of t.v)count[k]++;for(const k of t.p)covered[k]++;
     const example=choose();if(example)return example;for(const k of t.v)count[k]--;for(const k of t.p)covered[k]--;selected.pop();
   }return null;
 }
 return choose();
}
function alternateSearch(signatures){
 const N=12,idx=Array.from({length:N},(_,j)=>j),degree=signatures.map(r=>r.d),h=signatures.map(r=>r.h),pc=Array.from({length:4096},(_,m)=>{let u=m,n=0;while(u){u-=u&-u;n++;}return n;});
 function setChoices(i) {
   let ret=[0];for(let d=1;d<=5;d++){
     const g=idx.filter(j=>j!==i&&degree[j]===d),num=signatures[i].input[d],choices=[];
     for(let m=0;m<1<<g.length;m++)if(pc[m]===num)choices.push(g.reduce((b,j,t)=>(m>>t&1)?b|1<<j:b,0));
     ret=ret.flatMap(x=>choices.map(y=>x|y));
   }return ret;
 }
 // Two masks determine both directions and the number of common incoming arcs.

 const histogram=Array(6).fill(0);for(const s of signatures)histogram[s.d]++;
 const flex=idx.map(i=>idx.map(j=>Array.from({length:3},(_,state)=>{
   const out=Number(state===1),rev=Number(state===2),opts=pairDomain(signatures[i],signatures[j],out,rev,histogram);
   return Array.from({length:11},(_,common)=>opts.filter(v=>v.common===common).reduce((ans,v)=>ans|(1<<(5*v.overlap+v.delta)),0));
 })));
 let witness=null; const decomposed=new Map();function options(a,b){
   const key=a+1048576*b;if(decomposed.has(key))return decomposed.get(key);
   const vals=[];for(let e=0;e<20;e++){if(a&(1<<e))vals.push(e);if(b&(1<<e))vals.push(25+e);}
   const z={vals,lo:Math.min(...vals.map(e=>e%5)),hi:Math.max(...vals.map(e=>e%5)),
     hmin:Math.min(...vals.map(e=>Math.floor(e/5)%5)),hmax:Math.max(...vals.map(e=>Math.floor(e/5)%5)),amin:a?0:1,amax:b?1:0};
   decomposed.set(key,z);return z;
 }
 let nodes=0,k4=0,filtered=0;
 function supports(ds,i,mask){
   const goals=[degree[i],2*h[i],4],blocks=[];let l=0,high=0,ls=0,hs=0,la=0,ha=0;
   for(let j=11;j>=0;j--)if(i!==j){let no=0,yes=0;const incoming=mask>>j&1,base=incoming*(degree[j]-1);
     for(const m of ds[j]){if(m&(1<<i)){if(!incoming)yes|=flex[i][j][1][pc[m&mask]];}
       else no|=flex[i][j][incoming?2:0][pc[m&mask]];}
     if(!no&&!yes)return false;const v=options(no,yes);blocks.push(v.vals);
     l+=v.lo;high+=v.hi;ls+=v.hmin;hs+=v.hmax;la+=v.amin;ha+=v.amax;
     if(l>4||ls>goals[1]||la>goals[0])return false;
   }
   if(high<4||hs<goals[1]||ha<goals[0])return false;
   // Work backwards from the exact remaining budgets; memoize locally.
   blocks.sort((a,b)=>a.length-b.length);const memo=new Uint8Array(11*210);
   function spend(t,a,s,d){if(t===11)return a+s+d===0;const k=210*t+35*a+5*s+d;if(memo[k])return false;
     for(const x of blocks[t]){const da=Math.floor(x/25),ds=Math.floor(x/5)%5,dd=x%5;
       if(da<=a&&ds<=s&&dd<=d&&spend(t+1,a-da,s-ds,d-dd))return true;}
     memo[k]=1;return false;
   }return spend(0,...goals);
 }
 function forbidden(ds){
   const may=ds.map(ms=>ms.reduce((a,b)=>a|b,0)),holeCount=Array(N).fill(0),must=new Set();
   for(let m=0;m<4096;m++)if(pc[m]===4){let fork=false,z=0,rest=m;
     for(const i of idx)if(m&(1<<i)){if(!h[i]){z++;rest^=1<<i;}
       let canPoint=0;for(const j of idx)if((m&(1<<j))&&(may[j]&(1<<i)))canPoint++;
       if(canPoint>=2){fork=true;break;}}
     if(fork)continue;if(z>=2)return true;
     if(z===1&&!must.has(rest)){must.add(rest);if(must.size>6)return true;for(const j of idx)if((rest&(1<<j))&&++holeCount[j]>h[j])return true;}
   }return false;
 }

 const classes=signatures.map(s=>JSON.stringify([s.d,s.h,s.input]));
 const initial=idx.map(setChoices);
 function representatives(i,list,fixed){
   const groups=new Map();
   for(let j=0;j<12;j++)if(i!==j){
     let key=classes[j];
     for(const [v,mask] of fixed)key+=';'+(j===v?'v':String((mask>>j)&1));
     groups.set(key,(groups.get(key)||0)|(1<<j));
   }
   const masks=Array.from(groups.values()),seen=new Set(),result=[];
   for(const m of list){const key=masks.map(c=>pc[m&c]).join('.');if(!seen.has(key)){seen.add(key);result.push(m);}}
   return result;
 }
 function solve(ds,fixed,initialLevel){
   nodes++;
   if(!initialLevel){
     for(;;){let dirty=false;
       const ordered=idx.slice().sort((a,b)=>ds[a].length-ds[b].length||signatures[a].h-signatures[b].h);
       for(const i of ordered){const old=ds[i],ok=old.filter(m=>supports(ds,i,m));if(!ok.length)return false;
         if(old.length!==ok.length){filtered+=old.length-ok.length;dirty=true;ds[i]=ok;}}
       if(forbidden(ds)){k4++;return false;}if(!dirty)break;
     }
   }
   let target=-1,small=null;const skip=new Set(fixed.map(t=>t[0]));
   for(const i of idx){if(ds[i].length===1||skip.has(i))continue;
     const reps=representatives(i,ds[i],fixed);
     if(small===null||reps.length<small.length){target=i;small=reps;if(reps.length===1)break;}
   }
   if(target<0){witness=completeHoles(signatures,ds.map(row=>row[0]),histogram);return !!witness;}
   for(const mask of small){const child=ds.slice();child[target]=[mask];if(solve(child,[...fixed,[target,mask]],false))return true;}
   return false;
 }
 const possible=solve(initial,[],true);return {possible,nodes,k4,filtered,witness};
}

module.exports={edgeHistograms,balancedSignatures,makeRowSieve,incomingSignatures,alternateSearch};
