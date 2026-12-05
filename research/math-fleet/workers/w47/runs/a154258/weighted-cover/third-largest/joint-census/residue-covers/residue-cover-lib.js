function residueCover(xs0) {
  const b=2;
  const xs=xs0.slice().sort((a,b)=>a-b), k=xs.length;
  const g=(a,b)=>b?g(b,a%b):a;
  const l=(a,b)=>a/g(a,b)*b;
  const M=xs.reduce(l,1);
  if(xs.some(r=>r<=2)) return {ok:true,steps:0,reason:"single period",M};
  if(xs.reduce((a,r)=>a+2*M/r,0)<M) return {ok:false,steps:0,reason:"density",M};
  const comps=[];
  for(let i=0;i<k;i++){
    let combined=[i];
    for(let j=comps.length-1;j>=0;j--){
      if(comps[j].some(h=>g(xs[h],xs[i])>1)) combined.push(...comps.splice(j,1)[0]);
    }
    comps.push(combined);
  }
  if(comps.length>1){
    const ok=comps.some(v=>residueCover(v.map(i=>xs[i])).ok);
    return {ok,steps:0,reason:"coprime components",M};
  }
  const full=Array.from({length:M},(_,i)=>i), caps=xs.map(()=>2);
  let steps=0, witness=null;const choices=xs.map(()=>[]);
  function search(remaining){
    steps++;
    if(!remaining.length){witness=choices.map(v=>v.slice());return true}
    const stats=xs.map((r,i)=>{
      let counts=new Array(r).fill(0);
      if(!caps[i]) return {counts,upper:0,first:0,second:0};
      for(const j of remaining)counts[j%r]++;
      let first=0,second=0;
      for(const n of counts){if(n>first){second=first;first=n}else if(n>second)second=n}
      return {counts,first,second,upper:first+(caps[i]===2?second:0)};
    });
    const upper=stats.reduce((a,t)=>a+t.upper,0);
    if(upper<remaining.length)return false;
    let best=[],bestSize=k+1;
    for(const j of remaining){
      const options=[];
      for(let i=0;i<k;i++){
        if(!caps[i])continue;
        const st=stats[i],a=j%xs[i],count=st.counts[a];
        const rest=caps[i]===2?(count===st.first?st.second:st.first):0;
        if(upper-st.upper+count+rest>=remaining.length) options.push([i,a,count]);
      }
      if(!options.length)return false;
      if(options.length<bestSize){best=options;bestSize=options.length;
        if(bestSize===1)break;
      }
    }
    best.sort((a,b)=>b[2]-a[2]);
    for(const [i,a] of best){
      caps[i]--;choices[i].push(a);
      const ok=search(remaining.filter(j=>j%xs[i]!==a));
      choices[i].pop();caps[i]++;
      if(ok)return true;
    }
    return false;
  }
  for(let d=1;2*d<=xs[0];d++){
    caps[0]=0;choices[0]=[0,d];
    if(search(full.filter(j=>j%xs[0]!==0&&j%xs[0]!==d)))return {ok:true,steps,M,witness};
  }
  return {ok:false,steps,M};
}
function classifyCovers(data, cover, memo) {
  const g=(a,b)=> b?g(b,a%b):a, l=(a,b)=>a/g(a,b)*b;
  const valid=[], hist={}; let largest=0, full=0, recursive=0, examined=0;
  let sumSteps=0,maxSteps=0;
  function test(qs){
    const key=qs.slice().sort((a,b)=>a-b).join(",");
    if(!memo.has(key)){
      const r=cover(qs); memo.set(key,r); sumSteps+=r.steps; maxSteps=Math.max(maxSteps,r.steps);
    }
    return memo.get(key).ok;
  }
  for(const xs of data){
    examined++;
    if(!test(xs))continue;
    full++;
    const k=xs.length, lim=(1<<k)-1;
    let ok=true;
    for(let mask=1; mask<lim&&ok; mask++){
      let f=1;
      for(let i=0;i<k;i++)if(mask&(1<<i))f=l(f,xs[i]);
      const qs=[];
      for(let i=0;i<k;i++)if(!(mask&(1<<i)))qs.push(xs[i]/g(f,xs[i]));
      if(!test(qs))ok=false;
    }
    if(!ok)continue;
    recursive++;
    const j=xs.reduce(l,1);
    largest=Math.max(largest,j);hist[j]=(hist[j]||0)+1;valid.push(xs);
  }
  return {tuples:valid,examined,full,recursive,joints:Object.keys(hist).length,largest,maximal:valid.filter(xs=>xs.reduce(l,1)===largest),hist,extra_search_nodes:sumSteps,max_search:maxSteps};
}
module.exports = {residueCover, classifyCovers};
