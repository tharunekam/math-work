/** Search all physical boards extending a prescribed set. Each fork partitions by one undecided site. */
export function extendPhysical(fixed, target, limit = Infinity) {
  const n=90, bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)), full=(1n<<90n)-1n;
  const pop=w=>{let k=0;while(w){w&=w-1n;k++;}return k;};
  const index=new Map(bit.map((v,i)=>[v,i]));
  const pts=w=>{const r=[];while(w){const b=w&-w;r.push(index.get(b));w^=b;}return r;};
  const count=pop(fixed);
  const residual=new Set();
  for(let d=1;3*d<n;d++)for(let a=0;a+3*d<n;a++){
    const w=(bit[a]|bit[a+d]|bit[a+2*d]|bit[a+3*d])&~fixed;
    if(!w)throw Error('initial seed contains a progression');residual.add(w);
  }
  let forbidden=0n;
  for(const w of residual)if((w&(w-1n))===0n)forbidden|=w;
  const ordered=[...residual].filter(w=>!(w&forbidden)).sort((a,b)=>pop(a)-pop(b));
  const minimal=[];
  for(const w of ordered)if(!minimal.some(t=>(w&t)===t))minimal.push(w);
  let nodes=0;const answers=[];
  function visit(held,open,need,edges){
    if(++nodes>limit)throw Error('node limit '+limit);
    if(need===0){answers.push(held.toString());return;}
    const size=pop(open);
    if(size<need)return;
    let used=0n, spare=size-need;
    const scores=new Float64Array(n);
    for(const w of edges){
      if(!(w&used)){used|=w;if(--spare<0)return;}
      const p=pts(w), val=p.length===2?32:p.length===3?5:1;
      for(const i of p)scores[i]+=val;
    }
    let best=-1,selected=-1;
    for(const i of pts(open))if(scores[i]>best){best=scores[i];selected=i;}
    const b=bit[selected],rest=open^b, omit=[],include=[];
    let denied=0n;
    for(const w of edges){
      if(!(b&w)){omit.push(w);include.push(w);continue;}
      const remain=w^b;
      if(!remain)throw Error('unpropagated unit');
      if(!(remain&(remain-1n)))denied|=remain;else include.push(remain);
    }
    const surviving=include.filter(w=>!(w&denied));
    visit(held|b,rest&~denied,need-1,surviving);
    visit(held,rest,need,omit);
  }
  visit(fixed,full&~(fixed|forbidden),target-count,minimal);
  answers.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  if(new Set(answers).size!==answers.length)throw Error('overlapping branches');
  for(const s of answers){
    const w=BigInt(s);if(pop(w)!==target||(fixed&w)!==fixed)throw Error('bad attainer');
    for(let d=1n;3n*d<90n;++d)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))throw Error('bad progression');
  }
  return {seed:fixed.toString(),target,forced:pop(forbidden),constraints:minimal.length,nodes,answers};
}