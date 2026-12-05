(() => {
  function primeBase(q) {
    for (let p = 3; p*p <= q; p += 2) {
      if (q%p !== 0) continue;
      while (q%p === 0) q /= p;
      return q === 1 ? p : 0;
    }
    return q;
  }
  function visit(m, a, mode) {
    const equality = mode === "equality", genuine = mode !== "relaxed";
    const u = 2n ** BigInt(a+1), v = 2n ** BigInt(a) + 1n;
    let nodes = 0, largestCut = 0, maxDepth = 0;
    const solutions = new Set();
    function dfs(n,d,remaining,lo,prev,bases,room,path) {
      nodes++; maxDepth=Math.max(maxDepth,path.length);
      const diff=u*d-v*n;
      if (diff<=0n) {
        if (equality) {
          if (diff===0n) solutions.add(String(2n**BigInt(a)*d));
        } else if(n<2n*d) return path;
        return null;
      }
      if (equality && room<=0) return null;
      // q is the smallest unused denominator. With y=1/(q-1)<=1, the
      // rest weighs at most (1+y)^b(1+2y)<=1+(3*2^b-1)y.
      const bound=1n+((3n*2n**BigInt(remaining)-1n)*n*v)/diff;
      function canReach(q) {
        const z=BigInt(q), b=BigInt(remaining);
        return n*v*(z+1n)**(b+1n) >= d*u*(z-1n)*z**b &&
          (!equality || n*v*(z+1n)**BigInt(room) >= d*u*z**BigInt(room));
      }
      if (!canReach(lo)) return null;
      // Binary search the first odd denominator lost to the exact envelope.
      let low=0, high=1;
      while (BigInt(lo+2*high)<=bound && canReach(lo+2*high)) high*=2;
      if (!Number.isSafeInteger(lo+2*high)) throw Error("inexact index");
      while(low+1<high) {
        const half=Math.floor((low+high)/2);
        if (BigInt(lo+2*half)<=bound && canReach(lo+2*half)) low=half;
        else high=half;
      }
      const cut=lo+2*high;
      largestCut=Math.max(largestCut,cut);
      function add(q, chain) {
        let base=0;
        if (genuine || chain) {
          base=primeBase(q);
          if (!base || (chain && q!==base) || (genuine && bases.includes(base))) return null;
        }
        let rem=q+1,cost=0;
        while(rem%2===0) {rem/=2;cost++;}
        if (equality && cost>room) return null;
        const z=BigInt(q);
        return dfs(n*(z+1n),d*z,remaining-(chain?0:1),q+(genuine?2:0),
                   chain?q:prev,genuine?[...bases,base]:[],room-cost,[...path,[chain?"C":"B",q]]);
      }
      if(remaining) for(let q=lo;q<cut;q+=2) {const w=add(q,false); if(w) return w;}
      if(prev) {
        for(let t=2*prev;t-1<cut;t*=2) if(t-1>=lo) {const w=add(t-1,true);if(w)return w;}
      } else {
        for(let q=lo;q<cut;q+=2){const w=add(q,true);if(w)return w;}
      }
      return null;
    }
    const witness=dfs(1n,1n,m,3,0,[],a+1,[]);
    return {m,a,mode,nodes,largestCut,maxDepth,witness,solutions:[...solutions].sort((x,y)=>Number(x)-Number(y))};
  }
  const relaxed=[], genuine=[], equality=[];
  for(const [m,h] of [[0,3],[1,8],[2,17]]) for(const a of [h-1,h]) relaxed.push(visit(m,a,"relaxed"));
  for(const [m,h] of [[0,3],[1,7],[2,13],[3,23]]) {
    for(const a of [h-1,h]) genuine.push(visit(m,a,"actual"));
    for(let a=1;a<h;a++) equality.push(visit(m,a,"equality"));
  }
  const o={relaxed,genuine,equality};
  if(typeof process!=="undefined") process.stdout.write(JSON.stringify(o,null,2)+"\n");
  return o;
})()
