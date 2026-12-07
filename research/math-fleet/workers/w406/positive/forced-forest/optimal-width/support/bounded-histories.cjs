'use strict';

// Enumerate the arithmetic part of the registered finite prime-43 recurrence.

// W43, W36 and W114 supplied the original traces. Each mode is independent.

// Cross-check the decimal state, the removed support and the exact endpoint fraction
// on every edge of the bounded ascending graph.
function replay(limit,depth) {
  const prime=new Uint8Array(limit+1).fill(1); prime[0]=prime[1]=0;
  for(let p=2;p*p<=limit;p++)if(prime[p])for(let n=p*p;n<=limit;n+=p)prime[n]=0;
  const counts={levels:Array(depth+1).fill(0),edges:0,states:0,threes:[0,0,0],
                primes:new Set(),ratios:new Set(),maxSupport:0};
  function visit(b,c,D,X,level) {
    const K=X.reduce((a,x)=>a*BigInt(x),3n**BigInt(c+1));
    const ratio=(D/2n).toString()+"/"+K.toString();
    if(counts.ratios.has(ratio))throw Error("Repeated reduced endpoint "+ratio);
    counts.ratios.add(ratio); counts.states++; counts.levels[level]++;
    counts.maxSupport=Math.max(counts.maxSupport,X.length);
    if(level===depth)return;
    for(let mask=0;mask<2**X.length;mask++) {
      let u=1;const U=[];
      for(let t=0;t<X.length;t++)if(mask&(1<<t)){u*=X[t];U.push(X[t]);if(u>limit+1)break;}
      if(u>limit+1)continue;
      for(let j=0;j<=c;j++)for(let k=0,v=3**j*u;v<=limit+1;k++,v*=2) {
        const p=v-1;if(p<=b||!prime[p])continue;
        let kFast=0,t=v;while(!(t%2)){t/=2;kFast++;}
        const jFast=p%9===8?2:p%3===2?1:0;
        const Ufast=X.filter(x=>v%x===0);
        if(kFast!==k||jFast!==j||p%27===26||Ufast.join()!==U.join())throw Error("Incorrect forward decode at "+p);
        counts.primes.add(p);counts.edges++;counts.threes[j]++;
        visit(p,c-j,D*(2n**BigInt(k)),X.filter(x=>!U.includes(x)).concat(p),level+1);
      }
    }
  }
  visit(43,2,2n**24n,[13,19,31,43],0);
  return {largestPrime:limit,maxDepth:depth,states:counts.states,edges:counts.edges,
    levelCounts:counts.levels,edgeThreeValuations:counts.threes,distinctPrimes:counts.primes.size,
    distinctEndpointRatios:counts.ratios.size,maximalSupportSize:counts.maxSupport};
}

// Generate every arithmetic transition from two powers, the remaining threes
// and an actual subset of the current support. Capture the smallest attainable
// final prime and a concrete path for each length.
function minimumFloors(limit) {
  const prime=new Uint8Array(limit+1).fill(1);prime[0]=prime[1]=0;
  for(let p=2;p*p<=limit;p++)if(prime[p])for(let v=p*p;v<=limit;v+=p)prime[v]=0;
  const min=[],counts=[],sample=[],word=[];
  function walk(b,c,X,d) {
    counts[d]=(counts[d]||0)+1;
    if(min[d]===undefined||b<min[d]){min[d]=b;sample[d]=word.slice();}
    if(d===46)return;
    const subsets=[[1,0]];
    for(let i=0;i<X.length;i++){
      for(let j=subsets.length-1;j>=0;j--){
        const v=X[i]*subsets[j][0];if(v<=limit+1)subsets.push([v,subsets[j][1]|(1<<i)]);
      }
    }
    for(const [u,mask] of subsets)for(let j=0;j<=c;j++) {
      for(let v=2*(3**j)*u;v<=limit+1;v*=2) {
        const p=v-1;if(p<=b||!prime[p])continue;
        const next=X.filter((_,i)=>!(mask&(1<<i)));next.push(p);
        word.push(p);walk(p,c-j,next,d+1);word.pop();
      }
    }
  }
  walk(43,2,[13,19,31,43],0);
  return {inclusivePrimeBound:limit,states:counts.reduce((a,b)=>a+b,0),countsByDepth:counts,
    minimumPrimeByDepth:min,witnessForMinimumPrime:sample};
}

// The independent computation runs over primes in ascending order. A selected
// prime consumes exactly those existing factors above three dividing p+1,
// consumes its three valuation from the common budget, and adds its own token.
// Forget an available token only after the last recipe that could consume it.
// Histories with identical remaining resources then have the same legal futures.
function flowBound(limit,options={}) {
  const spf=new Uint32Array(limit+2);for(let i=2;i<=limit+1;i++){if(!spf[i]){
    spf[i]=i;if(i*i<=limit+1)for(let j=i*i;j<=limit+1;j+=i)if(!spf[j])spf[j]=i;
  }}
  const initial=[13,19,31,43],index=new Map(initial.map((v,i)=>[v,i])),events=[];
  for(let p=44;p<=limit;p++)if(spf[p]===p) {
    let m=p+1,j=0;while(m%2===0)m/=2;while(m%3===0){m/=3;j++}if(j>2)continue;
    let mask=0n,valid=true;
    while(m>1){const a=spf[m];m/=a;if(m%a===0||!index.has(a)){valid=false;break;}
      mask|=1n<<BigInt(index.get(a));}
    if(valid){const bit=1n<<BigInt(index.size);index.set(p,index.size);events.push({p,j,wants:mask,produces:bit});}
  }
  const last=[],dead=new Array(events.length).fill(0n);
  for(const [p,i] of index){const bit=1n<<BigInt(i);let end=-1;
    for(let k=events.length-1;k>=0;k--){if((events[k].wants&bit)!==0n){end=k;break}}
    if(end>=0)dead[end]|=bit;else if(i>=initial.length)dead[i-initial.length]|=bit;
    last.push(end);
  }
  const initialMask=initial.reduce((m,_,i)=>last[i]>=0?m|(1n<<BigInt(i)):m,0n);
  let dp=new Map([[(initialMask<<2n)|2n,{n:1n,d:0,path:0n}]]),maxStates=dp.size,deep=0;
  const minimum=[43],words=[[]];const countAll=options.count!==false;
  for(let k=0;k<events.length;k++){
    const e=events[k],out=new Map(),clear=~dead[k];
    function put(key,n,d,path){
      let r=out.get(key);if(!r){out.set(key,{n,d,path});return;}
      if(countAll)r.n+=n;if(d>r.d){r.d=d;r.path=path;}
    }
    for(const [key,r] of dp){const mask=key>>2n,c=Number(key&3n);
      const canTake=c>=e.j&&(mask&e.wants)===e.wants;
      if(countAll||!canTake||e.j||(e.wants&clear))put(((mask&clear)<<2n)|BigInt(c),r.n,r.d,r.path);
      if(canTake){
        const next=(((mask^e.wants)|e.produces)&clear),newPath=r.path|e.produces;
        put((next<<2n)|BigInt(c-e.j),r.n,r.d+1,newPath);
        if(r.d+1>deep){deep=r.d+1;minimum.push(e.p);
          words.push(events.slice(0,k+1).filter(x=>x.produces&newPath).map(x=>x.p));}
      }
    }dp=out;maxStates=Math.max(maxStates,dp.size);
    if(options.maxStates && dp.size>options.maxStates) throw Error("Frontier size limit reached at "+e.p);
  }
  return {bound:limit,transitionRecipes:events.length,largestLiveStateTable:maxStates,
    allHistories:countAll?[...dp.values()].reduce((a,r)=>a+r.n,0n).toString():null,
    deepest:deep,minimumPrimeByDepth:minimum,witnessForMinimumPrime:words};
}

// The existence of each prime alone is decided by its uniquely required
// ancestors. Two distinct consumers may not spend the same non-three token.
// Every surviving ancestor list is itself a witness when read in ascending order.
function closureBound(limit) {
  const spf=new Uint32Array(limit+2);for(let i=2;i<=limit+1;i++)if(!spf[i]){
    spf[i]=i;if(i*i<=limit+1)for(let j=i*i;j<=limit+1;j+=i)if(!spf[j])spf[j]=i;
  }
  const initial=new Set([13,19,31,43]),events=new Map();let longest={p:43,word:[]};
  let squareRejected=0, unavailable=0, threeRejected=0, conflictRejected=0, tooDeep=0, tested=0;
  for(let p=44;p<=limit;p++)if(spf[p]===p){
    tested++;let m=p+1,j=0;while(m%2===0)m/=2;while(m%3===0){m/=3;j++;}
    if(j>2){threeRejected++;continue;}
    const wants=[];let repeated=false;
    while(m>1){const q=spf[m];m/=q;if(m%q===0){repeated=true;break}wants.push(q);}
    if(repeated){squareRejected++;continue;}
    if(wants.some(q=>!initial.has(q)&&!events.has(q))){unavailable++;continue;}
    const required=new Set();for(const q of wants)if(events.has(q))for(const a of events.get(q).word)required.add(a);
    const word=[...required].sort((a,b)=>a-b);word.push(p);if(word.length>46){tooDeep++;continue;}
    const used=new Set();let spent=0,conflict=false;
    for(const a of word){const row=a===p?{j,wants}:events.get(a);spent+=row.j;
      for(const q of row.wants){if(used.has(q)){conflict=true;break;}used.add(q);}if(conflict)break;}
    if(conflict){conflictRejected++;continue;}if(spent>2){threeRejected++;continue;}
    events.set(p,{p,j,wants,word});
    if(word.length>longest.word.length)longest={p,word};
  }
  return {bound:limit,testedPrimesAbove43:tested,reachable:events.size,
    rejections:{squareRejected,unavailable,threeRejected,conflictRejected,tooDeep},
    minimalAncestorSizeMaximum:longest.word.length,example:longest,
    largest:[...events.keys()].at(-1),reachablePrimes:[...events.keys()]};
}

const methods={decode:replay,depth:minimumFloors,flow:flowBound,maximum:bound=>flowBound(bound,{count:false}),ancestors:closureBound};
const [mode="flow",raw="65536"]=process.argv.slice(2);
const bound=Number(raw);
if(!Object.hasOwn(methods,mode)||!Number.isSafeInteger(bound)||bound<43||bound>16777216) throw Error("Use decode, depth, flow, maximum or ancestors and an integer bound in [43, 16777216].");
const result=mode==="decode"?replay(bound,46):methods[mode](bound);
process.stdout.write(JSON.stringify(result)+"\n");