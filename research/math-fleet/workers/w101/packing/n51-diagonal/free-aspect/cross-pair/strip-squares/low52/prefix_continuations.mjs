// The catalogue contains physical square inventories. Examine every feasible
// disjoint family that includes a new strip descendant through N, including
// any possible one-square complement, and solve exact cover on the same pool.
export function prefixContinuations(baseline, strip, maximum) {
  const bits=Array.from({length:maximum},(_,i)=>1n<<BigInt(i));
  const data=new Map(),old=new Set(baseline),novel=[],full=n=>(1n<<BigInt(n))-1n;
  function insert(hex) {
    if(data.has(hex))return data.get(hex);
    const mask=BigInt("0x"+hex);let count=0,area=0,max=0;
    for(let i=0;i<bits.length;i++)if(mask&bits[i]){count++;max=i+1;area+=max*(max+1)}
    const s=Math.round(Math.sqrt(area));
    if(mask>full(maximum)||!count||s*s!==area)throw Error("Invalid positive square inventory");
    const board={hex,mask,count,area,max,side:s};data.set(hex,board);return board;
  }
  for(const h of baseline)insert(h);
  for(const h of new Set(strip)){const a=insert(h);if(!old.has(h))novel.push(a)}
  const pool=[...data.values()],out=[];
  let cases=0,nodes=0,probes=0,families=0;
  for(const anchor of novel) {
    const compatible=pool.filter(b=>!(b.mask&anchor.mask));
    for(let n=anchor.max;n<=maximum;n++) {
      if(n%4===1||full(n)===anchor.mask)continue;
      const all=full(n),total=n*(n+1)*(n+2)/3,allowed=compatible.filter(b=>b.max<=n);
      const by=bits.slice(0,n).map(bit=>allowed.filter(b=>b.mask&bit)),dead=new Set(),choice=[];
      function search(rem) {
        nodes++;if(!rem)return true;
        const hex=rem.toString(16);
        if(data.has(hex)){choice.push(hex);return true}
        if(dead.has(hex))return false;dead.add(hex);
        let target;for(let k=n-1;k>=0;k--)if(rem&bits[k]){
          if(!by[k].length)return false;
          if(!target||target.length>by[k].length)target=by[k];
        }
        for(const b of target){probes++;if(b.mask&~rem)continue;
          choice.push(b.hex);if(search(rem^b.mask))return true;choice.pop()}
        return false;
      }
      cases++;
      if(search(all^anchor.mask))return {N:n,complete:[anchor.hex,...choice],cases,nodes,probes};
      const extra=[];
      function unknown(start,used,count,area) {
        families++;const rest=all^used,A=total-area,side=Math.round(Math.sqrt(A));
        if(rest&&side>0&&A===side*side&&!(rest>>BigInt(side-1)))
          out.push({anchor:anchor.hex,other:extra.slice(),N:n,side,remaining:rest.toString(16),count:n-count});
        for(let i=start;i<allowed.length;i++){const b=allowed[i];if(b.mask&used)continue;
          extra.push(b.hex);unknown(i+1,used|b.mask,count+b.count,area+b.area);extra.pop()}
      }
      unknown(0,anchor.mask,anchor.count,anchor.area);
    }
  }
  return {N:null,known:pool.length,anchors:novel.length,cases,nodes,probes,checked_square_families:families,one_square_tails:out};
}
