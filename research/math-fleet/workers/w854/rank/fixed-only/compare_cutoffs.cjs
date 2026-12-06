function optimizeCut(anchors,existing,cut) { let countPrimes=1;
  const max=590237761, words=new Uint32Array((max>>>6)+1); words.fill(0xffffffff);words[0]&=~1;
  for(let p=3;p<cut;p+=2){let prime=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){prime=false;break}if(!prime)continue;countPrimes++;
    for(let i=(p*p)>>1;i<=(max>>1);i+=p)words[i>>>5]&=~(1<<(i&31));}
  function ones(x){x-=x>>>1&1431655765;x=(x&858993459)+(x>>>2&858993459);return ((x+(x>>>4)&252645135)*16843009)>>>24;}
  const small=new Uint16Array(words.length),big=new Uint32Array((words.length>>>10)+1);let count=1;
  for(let w=0;w<words.length;w++){if(!(w&1023))big[w>>>10]=count;small[w]=count-big[w>>>10];count+=ones(words[w]);}
  function rough(x){const i=(x-1)>>1,w=i>>>5,m=(i&31)+1;return big[w>>>10]+small[w]+ones(words[w]&(m===32?-1:(1<<m)-1));}
  const all=anchors.map(([x,r])=>[x,r,rough(x)]).sort((a,b)=>a[0]-b[0]); const keep=new Set(existing.map(r=>r[0]));const aims=[1868322,5439831,13035617,30841311];
  function simulate(list,record=false){let paths=[],steps=[],ends=[],used=new Set();for(let k=16;k<=19;k++){
    let a=1,n=0;while(a<aims[k-16]&&n<850){let x=k*(a+1322164)-20868474,lo=0,hi=list.length;
      while(lo<hi){const mid=(lo+hi)>>>1;if(list[mid][0]<=x)lo=mid+1;else hi=mid;}
      const before=list[lo-1],after=list[lo];const L=before?before[1]:0,R=after?after[1]-(after[2]-rough(x)):0;
      const base=Math.max(L,R),tag=L>=R?'left':'fixed839',origin=tag==='left'?before:after;const next=Math.max(a,base+1);n++;
      if(record&&next>a){used.add(origin[0]);paths.push([k,a,x,next,tag,origin[0],rough(x)-(countPrimes-1)]);}
      if(next===a)break;a=next;
    }steps.push(n);ends.push(a);if(!record&&a<aims[k-16])return {ok:false};}
    return {ok:ends.every((v,i)=>v>=aims[i]),steps,ends,used:[...used],paths};}
  const orders=[['low-first',(a,b)=>a[0]-b[0]],['high-first',(a,b)=>b[0]-a[0]],['interlaced',(a,b)=>(a[0]%17)-(b[0]%17)||a[0]-b[0]],['by-rank-digits',(a,b)=>(a[1]%61)-(b[1]%61)||b[0]-a[0]]];
  const baseline=simulate(all,true);if(!baseline.ok)throw Error('All 817 anchors fail');
  const orig=simulate(all.filter(a=>keep.has(a[0])),true);let best;const results=[];
  for(let frozen of [false])for(let [policy,cmp]of orders.slice(0,2)){let list=all.slice();for(let a of all.filter(x=>!frozen||!keep.has(x[0])).sort(cmp)){const trial=list.filter(x=>x!==a);if(simulate(trial).ok)list=trial;}
    let r=simulate(list,true);let used=new Set(r.used);list=list.filter(a=>used.has(a[0]));const extra=list.filter(a=>!keep.has(a[0])).length;
    const obj={frozen,policy,total:list.length,extra,steps:r.steps,relative:r.paths.filter(x=>x[4]==='fixed839').length};results.push(obj);
    if(!best||list.length<best.total||list.length===best.total&&extra<best.extra)best={...obj,anchors:list,paths:r.paths,ends:r.ends};
  }return {cut,primes:countPrimes,all:baseline.steps,existing:{ok:orig.ok,steps:orig.steps,ends:orig.ends},results,best};}
module.exports=optimizeCut;
