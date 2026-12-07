/** Complete physical upper certificates for the 45-site right half. */
export function capacities20() {
  const cap=new Uint8Array(1<<20);
  for(let w=1;w<cap.length;w++) {
    let d=1,hits=0;
    for(;3*d<20;d++) {
      hits=w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d));
      if(hits)break;
    }
    if(!hits)cap[w]=cap[w&(w-1)]+1;
    else {
      const b=hits&-hits;
      cap[w]=Math.max(cap[w^b],cap[w^(b<<d)],cap[w^(b<<(2*d))],cap[w^(b<<(3*d))]);
    }
  }
  return cap;
}

function partitions(cap) {
  const cache=new Map(),power=Array.from({length:21},(_,j)=>2**j-1);
  const value=new Uint8Array(46),choice=new Uint8Array(46);
  function best(mask) {
    if(cache.has(mask))return cache.get(mask);
    for(let i=44;i>=0;i--) {
      const shifted=Math.floor(mask/2**i)>>>0;
      let bound=46,take=1;
      for(let w=1;w<=Math.min(20,45-i);w++) {
        const v=cap[shifted&power[w]]+value[i+w];
        if(v<bound){bound=v;take=w;}
      }
      value[i]=bound;choice[i]=take;
    }
    const widths=[];
    for(let i=0;i<45;i+=choice[i])widths.push(choice[i]);
    const result={upper:value[0],widths};
    cache.set(mask,result);
    return result;
  }
  return {cache,best};
}

export function construct(lefts,cap) {
  const bits=Array.from({length:45},(_,j)=>1n<<BigInt(j)),position=new Map(bits.map((b,i)=>[b,i]));
  const full=(1n<<45n)-1n,progressions=[],bounds=partitions(cap);
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++) {
    let left=0n,right=0n;
    for(let j=0;j<4;j++){const s=a+j*d;if(s<45)left|=bits[s];else right|=bits[s-45];}
    if(right)progressions.push([left,right]);
  }
  const pop=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  const freq=new Map(),roots=[];
  function leaf(widths){
    const coarse=[];
    for(const w of widths) {
      if(coarse.length&&coarse[coarse.length-1]+w<=20)coarse[coarse.length-1]+=w;
      else coarse.push(w);
    }
    const key=coarse.join(',');
    freq.set(key,(freq.get(key)||0)+1);
    return key;
  }
  function visit(on,live,edges) {
    const score=bounds.best(Number(live));
    if(score.upper<=19)return leaf(score.widths);
    const gain=new Map(),votes=new Float64Array(45);
    for(const edge of edges) {
      const need=edge&~on,n=pop(need);
      if(n<2)throw Error('lost unit propagation');
      if(n===2){const a=need&-need,b=a^need;gain.set(a,(gain.get(a)??0n)|b);gain.set(b,(gain.get(b)??0n)|a);}
      for(let v=need;v;v&=v-1n)votes[position.get(v&-v)]+=n===2?32:n===3?4:1;
    }
    let best=0n,minimum=46,most=-1;
    for(let v=live&~on;v;v&=v-1n) {
      const b=v&-v,loss=gain.get(b)??0n,upper=bounds.best(Number(live&~loss)).upper;
      const weight=pop(loss)*10000+votes[position.get(b)];
      if(upper<minimum||upper===minimum&&weight>most){best=b;minimum=upper;most=weight;}
    }
    if(!best)throw Error('unresolved leaf');
    const next=live&~(gain.get(best)??0n);
    return [position.get(best),visit(on,live^best,edges.filter(e=>!(e&best))),
            visit(on|best,next,edges.filter(e=>!(e&~next)))];
  }
  for(const w of lefts) {
    const left=BigInt(w);
    const edges=[...new Set(progressions.filter(([l])=>(l&left)===l).map(([,r])=>r))];
    let banned=0n;
    for(const e of edges)if(!(e&(e-1n)))banned|=e;
    roots.push(visit(0n,full^banned,edges.filter(e=>!(e&banned))));
    if(bounds.cache.size>90000)bounds.cache.clear();
  }
  const keys=[...freq.keys()].sort((a,b)=>freq.get(b)-freq.get(a)||(a<b?-1:a>b?1:0));
  const ids=new Map(keys.map((p,i)=>[p,i])),data=[],lengths=[];
  function put(t){
    if(typeof t==='string'){
      const i=ids.get(t);if(i<210)data.push(45+i);else data.push(255,i&255,i>>>8);
    }else{data.push(t[0]);put(t[1]);put(t[2]);}
  }
  for(const tree of roots){const before=data.length;put(tree);lengths.push(data.length-before);}
  return {partitions:keys.map(k=>k.split(',').map(Number)),lefts,lengths,bytes:Uint8Array.from(data)};
}
