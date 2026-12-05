function coreFrontier(rowIndices, parity, ceiling, budget, core, cap, restricted=null) {
  const fib = [0n, 1n];
  while (fib.length <= Math.max(ceiling, ...rowIndices)) fib.push(fib.at(-2)+fib.at(-1));
  const shifts = [...new Set(rowIndices.flatMap(s => fib.slice(2, ceiling+1)
    .filter(y => Number((fib[s]+y)%2n)!==parity && ((fib[s]|y)&1n)).map(y => fib[s]+y*y)))]
    .sort((a,b)=>a<b?-1:a>b?1:0);
  const bits = shifts.map((_,i)=>1n<<BigInt(i));
  const full = (1n << BigInt(bits.length)) - 1n;
  function count(x) {let n=0;while(x){n++;x&=x-1n}return n}
  function gcd(a,b) {if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
  function power(a,e,m) {let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
  const cachePrime = new Map();
  function certifiedPrime(p) {
    if (cachePrime.has(p)) return cachePrime.get(p);
    if (p>=(1n<<64n)) return false;
    let d=p-1n,h=0;
    while(!(d&1n)){h++;d>>=1n}
    const answer=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(w=>{
      if(w%p===0n)return true;
      let z=power(w,d,p);
      if(z===1n||z===p-1n)return true;
      for(let i=1;i<h;i++){z=z*z%p;if(z===p-1n)return true}
      return false;
    });
    cachePrime.set(p,answer);
    return answer;
  }
  const labels=new Map();
  function primeGroup(p) {
    if(labels.has(p))return labels.get(p);
    const buckets=new Map();
    for(let i=0;i<shifts.length;i++){
      const r=shifts[i]%p;
      buckets.set(r,(buckets.get(r)??0n)|bits[i]);
    }
    const many=[...buckets.values()].filter(m=>count(m)>1);
    const o={p,tag:1n<<BigInt(labels.size),buckets,many,largest:many.reduce((a,m)=>Math.max(a,count(m)),1)};
    labels.set(p,o);
    return o;
  }
  const small=[];
  for(let q=3;q<=401;q+=2)if(!small.some(o=>q%Number(o.p)===0))small.push(primeGroup(BigInt(q)));
  const pair=shifts.map(()=>[]), wild=new Set();
  for(let i=1;i<shifts.length;i++)for(let j=0;j<i;j++){
    let d=shifts[i]-shifts[j], choices=[];
    while(!(d&1n))d>>=1n;
    for(const o of small)if(d%o.p===0n){
      choices.push([o.tag,o.buckets.get(shifts[i]%o.p)]);
      while(d%o.p===0n)d/=o.p;
    }
    if(d>1n){
      let block=[[d,0n]];
      for(let h=0;h<shifts.length;h++){
        const next=[];
        for(const [u,mask]of block){
          const g=gcd(shifts[h]-shifts[i],u);
          if(g===1n)next.push([u,mask]);
          else if(g===u)next.push([u,mask|bits[h]]);
          else {
            let rest=u, common=g;
            while(common>1n){rest/=common;common=gcd(rest,g)}
            if(rest>1n)next.push([rest,mask]);
            next.push([u/rest,mask|bits[h]]);
          }
        }
        block=next;
      }
      for(const [u,m] of block){
        if(certifiedPrime(u))choices.push([primeGroup(u).tag,m]);
        else {wild.add(m);choices.push([0n,m])}
      }
    }
    pair[i][j]=choices;
  }
  const groups=[...labels.values()].map(o=>({q:String(o.p),bins:[...o.buckets].filter(z=>count(z[1])>2).map(([r,m])=>[String(r),m,count(m)])})).filter(o=>o.bins.length);
  for(const m of wild)if(count(m)>2)groups.push({q:"unlabeled",bins:[["",m,count(m)]]});
  let nodes=0,cutoffs=0;let answer=null;
  function visit(mask,remaining,left,path){
    if(++nodes>cap)throw 'limit';const total=count(mask);if(total<=2*left){answer={path,uncovered:shifts.filter((x,i)=>mask&bits[i]).map(String),freePairs:left};return true}
    if(!left||!remaining.length)return false;
    const active=[];
    for(const g of remaining){const bins=[];let max=2;
      for(const [r,m,sz]of g.bins){const hit=m&mask,c=count(hit);if(c>2){bins.push([r,hit,c]);max=Math.max(c,max)}}
      if(bins.length)active.push({q:g.q,ref:g,bins,cap:max});
    }
    if(!active.length)return false;
    active.sort((a,b)=>b.cap-a.cap||a.bins.length-b.bins.length);
    const top=active.slice(0,left).reduce((a,o)=>a+o.cap-2,2*left);
    if(top<total){cutoffs++;return false}
    const o=active[0],rest=active.slice(1).map(x=>x.ref);
    const next=active[left]?.cap??2;
    const add=top-o.cap;
    for(const [r,hit,c]of o.bins.sort((a,b)=>b[2]-a[2])){
      if(c+add<total)break;
      if(visit(mask&~hit,rest,left-1,[...path,[o.q,r,c]]))return true;
    }
    return add+next>=total && visit(mask,rest,left,path);
  }
  const other=groups.filter(g=>!core.includes(Number(g.q)));
  const classes=core.map(p=>Array.from({length:p},(_,r)=>shifts.reduce((m,h,i)=>h%BigInt(p)===BigInt(r)?m|bits[i]:m,0n)));
  const results=[],totals={checked:0,nodes:0,negative:0,positive:0,unknown:0};
  function examine(pattern){nodes=0;cutoffs=0;let mask=full,k=budget;for(let i=0;i<core.length;i++){if(pattern[i]>=0){mask&=~classes[i][pattern[i]];k--}}
    let v;try{v=visit(mask,other,k,[])?'positive':'negative'}catch(e){if(e!=='limit')throw e;v='unknown'}
    totals.checked++;totals.nodes+=nodes;totals[v]++;if(v!=='negative')results.push([pattern.slice(),v,nodes]);}
  function gen(i,path){if(i===core.length){examine(path);return}for(let r=-1;r<core[i];r++)gen(i+1,[...path,r]);}
  if(restricted)for(const pattern of restricted)examine(pattern);else gen(0,[]);return{core,ceiling,budget,cap,totals,surviving:results};
}
const result = coreFrontier([2,4,5,7],1,77,12,[3,5,7,11],1000);
console.log(JSON.stringify(result));
