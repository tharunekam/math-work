/** Construct a physical-coordinate case tree whose leaves are bounded kernel reductions. */
export function partitionRegion(cap, a, b, leftTarget, rightTarget, leafLimit = 1600) {
  const board = (1n<<90n)-1n;
  const edges = [], through = Array.from({length:90},()=>[]);
  for(let d=1;3*d<90;d++) for(let i=0;i+3*d<90;i++){
    const points=[i,i+d,i+2*d,i+3*d];
    const edge=points.reduce((mask,j)=>mask|(1n<<BigInt(j)),0n);
    edges.push(edge);
    for(const j of points) through[j].push(edge);
  }
  function propagate(pool,required,family) {
    const missing = board ^ required;
    for(const edge of family){
      const gap = edge & missing;
      if(gap===0n) return 0n;
      if((gap & (gap-1n))===0n) pool &= ~gap;
    }
    return pool;
  }
  const population = x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
  const extract=(x,i,n)=>Number((x>>BigInt(i))&((1n<<BigInt(n))-1n));
  function bound(w,p,i,n) {
    const pool=extract(p,i,n), yes=extract(w,i,n);
    return Math.min(cap[pool],population(BigInt(yes))+cap[pool&~yes]);
  }
  function feasible(w,p) {
    return (w&p)===w && population(w & ((1n<<45n)-1n))<=leftTarget && population(w>>45n)<=rightTarget &&
      population(BigInt(extract(p,0,6)))+bound(w,p,6,20)+bound(w,p,26,19)>=leftTarget &&
      bound(w,p,45,20)+bound(w,p,65,19)+population(BigInt(extract(p,84,6)))>=rightTarget;
  }

  let positive=0n, absent=0n;
  for (let i=0; i<6; i++) for (const [code, j] of [[a,i],[b,89-i]]) {
    if (code & (1<<i)) positive |= 1n<<BigInt(j);
    else absent |= 1n<<BigInt(j);
  }
  const cost = result => typeof result === 'number' ? result : result.cost;
  const tree = result => typeof result === 'number' ? result : result.tree;
  function search(required, pool, start) {
    if (!feasible(required,pool)) return 1;
    let j=start;
    while (j<84 && ((pool & ~required) & (1n<<BigInt(j)))===0n) j++;
    if (j===84) throw Error('The upper frontier has a physical solution');
    const bit=1n<<BigInt(j), yes=required|bit;
    const left=search(required,pool&~bit,j+1);
    const right=search(yes,propagate(pool,yes,through[j]),j+1);
    const n=1+cost(left)+cost(right);
    return n<=leafLimit ? n : {cost:n,tree:[j,tree(left),tree(right)]};
  }
  const value=search(positive,propagate(board&~absent,positive,edges),6);
  let leaves=0,cuts=0,max=0;
  function measure(t) {
    if (typeof t==='number') {leaves++;max=Math.max(max,t);return;}
    cuts++;measure(t[1]);measure(t[2]);
  }
  const result=tree(value);measure(result);
  return {a,b,l:leftTarget,r:rightTarget,req:String(positive),off:String(absent),
          start:6,nodes:cost(value),leaves,cuts,max,tree:result};
}
