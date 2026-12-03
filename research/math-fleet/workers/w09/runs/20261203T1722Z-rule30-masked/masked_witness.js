/* Rule30 finite masked-east witness certificate.
   Run: node masked_witness.js > receipt.json
   No external dependencies. Exact BigInt row arithmetic in both orientations.
   The recorded finite result is not a proof of unbounded witnesses. */
"use strict";
function run() {
  const STOP=65540, M=27, end=STOP+M;
  const west=[], center=[], maskEast=[];
  const bit=(x,j)=>j<0?0:Number((x>>BigInt(j))&1n);
  const cap=(1n<<BigInt(M+1))-1n;
  let L=1n,R=1n;
  let scalar=new Map([[0,1]]);
  for(let t=0;t<=end;t++){
    const k=t-M;
    const fromL=Number(((k>=0?L>>BigInt(k):L<<BigInt(-k)))&cap);
    // R uses index t-j; reverse its M+1 sampled bits.
    let fromR=0;
    for(let j=-M;j<=0;j++) fromR|=bit(R,t-j)<<(j+M);
    const c=bit(L,t), east=bit(L,t+1);
    if(fromL!==fromR || c!==bit(R,t) || east!==bit(R,t-1))
      throw Error("orientation discrepancy at "+t);
    if(t<128){
      for(let j=-M;j<=1;j++)
        if(bit(L,t+j)!==(scalar.get(j)||0)) throw Error("scalar discrepancy");
      const next=new Map();
      for(let j=-t-1;j<=t+1;j++){
        const b=(scalar.get(j-1)||0)^((scalar.get(j)||0)|(scalar.get(j+1)||0));
        if(b)next.set(j,b);
      }
      scalar=next;
    }
    west.push(fromL); center.push(c); maskEast.push((1-c)*east);
    L=(L<<2n)^((L<<1n)|L);
    R=R^((R<<1n)|(R<<2n));
  }
  const records=[];
  for(let m=1;m<=M;m++){
    const seen=new Map(), fibers=new Map();
    let first=null,e=0;const low=(1<<m)-1;
    for(let h=0;h<m;h++)e|=maskEast[h]<<h;
    for(let t=0;t<=STOP;t++){
      const inner=(west[t]>>(M-m+1))&low;
      const w=(west[t]>>(M-m))&1;
      const key=(BigInt(inner)<<BigInt(m))|BigInt(e);
      const prior=seen.get(key);
      if(prior===undefined)seen.set(key,[t,w]);
      else if(prior[1]!==w&&first===null){
        const s=prior[0];
        const a=center.slice(s,s+m).join(""),b=center.slice(t,t+m).join("");
        if(a!==b||center[s+m]===center[t+m])throw Error("witness mismatch");
        first={s,t,west_bits:[prior[1],w],
          common_west_inner:Array.from({length:m},(_,i)=>(inner>>i)&1).join(""),
          common_mask:maskEast.slice(t,t+m).join(""),
          common_center_prefix:a,next_center_bits:[center[s+m],center[t+m]]};
      }
      let f=fibers.get(e);
      if(f===undefined){f=new Set();fibers.set(e,f);}
      f.add((inner<<1)|w);
      if(t<STOP)e=(e>>>1)|(maskEast[t+m]<<(m-1));
    }
    let maxFiber=0,pairs=0;
    for(const f of fibers.values()){maxFiber=Math.max(maxFiber,f.size);pairs+=f.size;}
    records.push({m,first,distinct_signatures:seen.size,
      distinct_masks:fibers.size,distinct_mask_west_pairs:pairs,max_fiber:maxFiber});
  }
  if(records[25].first?.s!==25639||records[25].first?.t!==63928||
     records[26].first!==null||records[26].distinct_signatures!==STOP+1)
    throw Error("unexpected finite certificate");
  return {schema_version:1,age_range:[0,STOP],computed_through:end,
    orientations_agree:true,scalar_crosscheck_through:127,
    largest_witness_radius_in_range:26,all_signatures_distinct_at_radius:27,
    records,scope:"finite ordinary computation only; no Lean or unbounded conclusion"};
}
if(typeof module!=="undefined"&&typeof require!=="undefined"&&require.main===module)
  console.log(JSON.stringify(run(),null,2));
