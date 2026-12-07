/** Decide whether a prefix can have at most budget different least prime factors. */
function searchLeastFactors(budget, parity, count) {
  const fib=[1,2];
  while(fib.at(-1)<=150000) fib.push(fib.at(-1)+fib.at(-2));
  const sums=new Set();
  for(const a of fib) for(const b of fib) {
    const h=a+b*b;
    if((a%2 || b%2) && h%2!==parity && h<=150000) sums.add(h);
  }
  const points=[...sums].sort((a,b)=>a-b).slice(0,count);
  const groups=[],limit=points.at(-1),composite=new Uint8Array(limit+1);
  for(let p=2;p<=limit;p++) {
    if(composite[p]) continue;
    for(let v=p*p;v<=limit;v+=p) composite[v]=1;
    if(p===2) continue;
    const options=new Map();
    for(let i=0;i<count;i++) {
      const r=points[i]%p;
      options.set(r,(options.get(r)||0n) | 1n<<BigInt(i));
    }
    const sizes=new Map();
    for(const h of points)sizes.set(h%p,(sizes.get(h%p)||0)+1);
    const max=Math.max(...sizes.values());
    if(max<2 && options.size<p)continue;
    groups.push({p,max,all:options.size===p,classes:[...options]});
  }
  function pop(a) {
    let c=0;
    while(a) {
      let x=Number(a&0xffffffffn);
      x-=((x>>>1)&0x55555555);
      x=(x&0x33333333)+((x>>>2)&0x33333333);
      c+=Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;
      a>>=32n;
    }
    return c;
  }
  const rejected=new Set(),chosen=[];
  let nodes=0;
  function visit(mask,countLeft,slots,index) {
    if(countLeft<=slots) return true;
    if(slots===0 || index===groups.length)return false;
    const key=index+":"+slots+":"+mask.toString(36);
    if(rejected.has(key))return false;
    nodes++;
    let gains=[];
    for(let g=index;g<groups.length;g++) {
      const group=groups[g];
      const minimum=gains.length===slots ? gains[0]:0;
      if(group.max-1<=minimum) continue;
      let best=0;
      for(const [_,option]of group.classes) {
        best=Math.max(best,pop(mask&option));
        if(best===group.max)break;
      }
      if(best-1<=minimum)continue;
      if(gains.length===slots)gains.shift();
      gains.push(best-1);gains.sort((a,b)=>a-b);
      if(slots+gains.reduce((a,b)=>a+b,0)>=countLeft)break;
    }
    if(slots+gains.reduce((a,b)=>a+b,0)<countLeft){rejected.add(key);return false}
    const group=groups[index],active=[];
    let missing=!group.all;
    for(const [r,option]of group.classes) {
      const part=mask&option, hits=pop(part);
      if(!hits)missing=true;
      else active.push({r,part,hits});
    }
    active.sort((a,b)=>b.hits-a.hits||a.r-b.r);
    for(const {r,part,hits}of active) {
      if(hits===1&&missing)continue;
      chosen.push([group.p,r]);
      if(visit(mask^part,countLeft-hits,slots-1,index+1))return true;
      chosen.pop();
    }
    if(missing && visit(mask,countLeft,slots,index+1))return true;
    rejected.add(key);
    return false;
  }
  const possible=visit((1n<<BigInt(count))-1n,count,budget,0);
  return {budget,parity,count,bound:points.at(-1),possible,nodes,chosen};
}
const results=[87,88].map(n=>searchLeastFactors(12,0,n));
console.log(JSON.stringify(results));
