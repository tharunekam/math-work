"use strict";

function check(ok, label) {
  if (!ok) throw Error(label);
}
function pc(x) {
  let n = 0;
  for (; x; x &= x - 1) ++n;
  return n;
}
function choose(n, k) {
  if (k < 0 || k > n) return 0;
  let b = 1;
  for (let i = 1; i <= k; ++i) b = b*(n-i+1)/i;
  return b;
}
function permutations(a, visit, at=0) {
  if (at === a.length) {
    visit(a);
    return;
  }
  for (let j=at; j<a.length; ++j) {
    [a[at],a[j]] = [a[j],a[at]];
    permutations(a, visit, at+1);
    [a[at],a[j]] = [a[j],a[at]];
  }
}
function cube(n) {
  return Array.from({length:1<<n}, (_,i)=>i);
}
function geometry(n, z) {
  const V = cube(n).filter(x=>pc(x)%2===z);
  const index = new Map(V.map((x,i)=>[x,i]));
  const cap = (1<<n)-1;
  const cells = V.map(x=>{
    const items = cube(n).map(K=>{
      let must = 0;
      for(let i=0;i<n;++i) if(K&(1<<i))
        for(let j=0;j<i;++j) if(K&(1<<j))
          must |= 1<<index.get(x^(1<<i)^(1<<j));
      return {must, size:pc(K)};
    }).sort((a,b)=>b.size-a.size);
    const witnesses = [];
    let up = 0, down = 0;
    for(let i=0;i<n;++i) if(!(x&(1<<i))) {
      let prior = 0;
      for(let j=0;j<n;++j) if(x&(1<<j))
        prior |= 1<<index.get(x^(1<<i)^(1<<j));
      witnesses.push(prior);
    }
    for(let i=0;i<n;++i) for(let j=0;j<i;++j) {
      const pair = (1<<i)|(1<<j);
      if((x&pair)===0) up |= 1<<index.get(x^pair);
      if((x&pair)===pair) down |= 1<<index.get(x^pair);
    }
    return {x,items,witnesses,up,down};
  });
  return {V,index,cells,cap};
}
function orderCensus(n,z) {
  const {V,cells}=geometry(n,z);
  const counts={orders:0, monotoneOrders:0, individualBounds:0,
                sharpMonotone:0, maximumMonotone:0};
  permutations(V.map((_,i)=>i), order=>{
    let earlier=0, monotone=true, total=0, winCount=0;
    const layer=Array(n+1).fill(0);
    for(const t of order) {
      const c=cells[t];
      const k=c.items.find(it=>(it.must&earlier)===it.must).size;
      const w=Number(c.witnesses.some(m=>(m&earlier)===m));
      const inv=pc(c.up&earlier), d=pc(c.x);
      check(k<=d+w+inv, "linear inversion error");
      const excess=Math.max(0,k-d-w);
      check(excess*excess<=2*inv, "quadratic inversion error");
      const local=(c.down&earlier)===c.down && (c.up&earlier)===0;
      if(local) check(k===d+w,"pointwise monotone formula");
      monotone &&= local;
      layer[d]+=w; winCount+=w; total+=k;
      ++counts.individualBounds;
      earlier |= 1<<t;
    }
    for(let r=0;r<=n;++r) check(layer[r]<=choose(n-1,r),"boundary layer rank");
    check(winCount<=V.length/2,"half the shore wins");
    if(monotone) {
      ++counts.monotoneOrders;
      counts.maximumMonotone=Math.max(counts.maximumMonotone,total);
      check(total<=(n+1)*V.length/2,"monotone cap");
      if(total===(n+1)*V.length/2) ++counts.sharpMonotone;
    }
    ++counts.orders;
  });
  return counts;
}
function boundaryRank(n,r) {
  const rows=cube(n).filter(x=>pc(x)===r);
  const index=new Map(rows.map((x,i)=>[x,i]));
  const pivots=new Map();
  for(const s of cube(n).filter(x=>pc(x)===r+1)) {
    let col=0n;
    for(let i=0;i<n;++i) if(s&(1<<i))
      col |= 1n << BigInt(index.get(s^(1<<i)));
    while(col) {
      const lead=col.toString(2).length;
      if(!pivots.has(lead)) {pivots.set(lead,col);break;}
      col ^= pivots.get(lead);
    }
  }
  check(pivots.size===choose(n-1,r),"full simplex boundary rank");
}
function checkBlocks() {
  let tests=0, local=0;
  const blockOrder=[];
  permutations([0,1,2,3], p=>blockOrder.push([...p]));
  // Two two-bit blocks and one dropped parity label. Test both a product
  // extension mixing the two ranks, and all context-dependent secondary ranks
  // from the chosen cyclic shifts of the arbitrary second-block order.
  const n=5, V=cube(4), subsets=cube(n);
  const w=[3,0,4,2,5];
  for(const a of blockOrder) for(const b of blockOrder) for(let mode=0;mode<3;++mode) {
    const r=x=>a.indexOf(x&3);
    const s=x=>b.indexOf(((x>>2)+(mode===2?(x&3):0))&3);
    const key=x=>mode===0 ? 32*(r(x)+s(x))+4*r(x)+s(x) : 4*r(x)+s(x);
    for(const x of V) {
      const down=Array.from({length:4},(_,i)=>key(x^(1<<i))<key(x));
      const credit=Math.max(w[0],w[1]+w[2],w[3]+w[4]);
      const limit=credit+down.reduce((v,d,i)=>v+(d?w[i+1]:0),0);
      let best=0;
      for(const K of subsets) {
        let legal=true, value=0;
        for(let i=0;i<n;++i) if(K&(1<<i)) {
          value+=w[i];
          for(let j=0;j<i;++j) if(K&(1<<j)) {
            const toggles=(i?1<<(i-1):0)^(j?1<<(j-1):0);
            if(key(x^toggles)>=key(x)) legal=false;
          }
        }
        if(legal) best=Math.max(best,value);
      }
      check(best<=limit,"weighted block comparison");
      ++local;
    }
    ++tests;
  }
  return {orders:tests,weightedPointwiseBounds:local};
}

function main() {
  const census = {};
  for(let n=2;n<=4;++n) for(let z=0;z<2;++z) census[n+"_"+z]=orderCensus(n,z);
  let ranks=0;
  for(let n=1;n<=10;++n) for(let r=0;r<=n;++r) {boundaryRank(n,r);++ranks;}
  console.log(JSON.stringify({shoreOrderCensus:census,boundaryRanks:ranks,blockComparisons:checkBlocks()},null,2));
}
main();
