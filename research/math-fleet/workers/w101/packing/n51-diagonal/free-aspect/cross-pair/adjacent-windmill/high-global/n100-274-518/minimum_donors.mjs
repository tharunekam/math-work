/** Minimum number of rigid donors in a disjoint cover, using sparse labels first. */
function minimumDonors(rectangles,target,budget=200000){
  const full=BigInt('0x'+target),masks=rectangles.map(x=>BigInt('0x'+x[2])),lists=new Map();
  for(let i=0;i<masks.length;i++)for(let z=masks[i];z;z&=z-1n){
    const bit=z&-z;if(!lists.has(bit))lists.set(bit,[]);lists.get(bit).push(i);
  }
  const bits=[...lists.keys()].sort((a,b)=>lists.get(a).length-lists.get(b).length);
  const pop=m=>{let n=0;for(;m;m&=m-1n)n++;return n;};
  for(const l of lists.values())l.sort((a,b)=>pop(masks[b])-pop(masks[a]));
  const memo=new Map([[0n,[0,-1]]]);let work=0;
  function visit(rem){
    if(memo.has(rem))return memo.get(rem)[0];
    if(++work>budget)return null;
    const first=bits.find(b=>rem&b);let best=Infinity,id=-1;
    if(!first)return Infinity;
    // Disconnected donor groups have additive minima. Removing an assigned
    // macro can split a large group into several adjacent-pair chains.
    let component=first,front=first;
    while(front){const bit=front&-front;front^=bit;for(const i of lists.get(bit)){
      const m=masks[i];if(m&~rem)continue;const added=m&~component;component|=added;front|=added;
    }}
    if(component!==rem){const a=visit(component),b=visit(rem^component);
      if(a===null||b===null)return null;memo.set(rem,[a+b,component]);return a+b;
    }
    for(const i of lists.get(first)){
      const m=masks[i];if(m&~rem)continue;
      const cost=visit(rem^m);if(cost===null)return null;
      if(cost+1<best){best=cost+1;id=i;}
    }
    memo.set(rem,[best,id]);return best;
  }
  const count=visit(full),ids=[];
  function collect(m){if(!m)return;const i=memo.get(m)[1];if(typeof i==='bigint'){collect(i);collect(m^i);}else{ids.push(i);collect(m^masks[i]);}}
  if(count!==null&&Number.isFinite(count))collect(full);
  return {count,ids,work,complete:count!==null};
}
export {minimumDonors};
