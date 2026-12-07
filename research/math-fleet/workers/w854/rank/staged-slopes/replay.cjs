function replayStockFile(source) {
  const queries=new Map(), stages=[], physical=source.split("namespace W854.CombinedSlopes")[0];
  const width=262144;
  function add(x,r) {
    if(queries.has(x)&&queries.get(x)!==r)throw Error("Inconsistent strict rank at "+x);
    queries.set(x,r);
  }
  let seed=1, previousEnd=0, retainedBlocks=0, scopes=0, actualRows=0;
  for(const [ns,cut,offset,number,countSmall] of [["SingleRank18",15430,0,454,1802],["LastRank19",24299,119013376,672,2700]]) {
    const body=physical.split("namespace W854."+ns+"\n")[1].split("end W854."+ns)[0];
    const blocks=new Map();let origin=offset,base=offset===0?0:13056615,expectedBlock=0;
    if(offset>0)add(2*origin+1,base+countSmall-1);
    const pattern=/private noncomputable def block(Run)?(\d+) : PLift \((?:runChecks|Checked) (\d+) (\d+) \[([^\]]+)\]/g;
    for(const m of body.matchAll(pattern)){
      const packed=!!m[1], tag=+m[2];
      if(+m[3]!==origin||+m[4]!==base||tag!==expectedBlock)throw Error("Nonadjacent encoded blocks");
      const vals=packed?m[5].split(",").map(Number):[...m[5].matchAll(/\((\d+),(\d+)\)/g)].map(v=>[+v[1],+v[2]]);
      if(!vals.length)throw Error("Empty physical certificate");
      if(packed) {
        if(vals.length>8)throw Error("Oversized empty run");
        for(const end of vals){origin+=width;base=end;add(2*origin+1,base+countSmall-1);expectedBlock++;}
      }else{
        if(vals.at(-1)[0]!==width)throw Error("Missing physical boundary");
        if(blocks.has(tag))throw Error("Repeated occupied block");
        const pair=new Map(vals);blocks.set(tag,pair);
        for(const [n,f] of vals)add(2*(origin+n)+1,f+countSmall-1);
        origin+=width;base=vals.at(-1)[1];expectedBlock++;
      }
      scopes++;
    }
    if(expectedBlock!==number)throw Error("Wrong physical coverage "+ns);
    retainedBlocks+=expectedBlock;
    for(const m of body.matchAll(/def values(\d+) : List ℕ := \[([^\]]+)\]/g)){
      const k=+m[1], values=m[2].split(",").map(Number), expr=body.split("theorem counts"+k+" :")[1].split(", trivial⟩")[0];
      const refs=[...expr.matchAll(/lowerRank (\d+) (\d+) (\d+) (\d+) boundary(\d+) block(\d+)\.down/g)];
      if(refs.length!==values.length)throw Error("Proof references do not cover the values");
      const start=seed;
      for(const [j,v] of values.entries()){
        const a=k*(seed+1322164)-20868473, r=refs[j], block=+r[5], t=+r[3], f=+r[4];
        if(a!==+r[1]||v-1!==+r[2]||block!==+r[6]||offset+block*width+t!==Math.floor(a/2)||!blocks.has(block)||blocks.get(block).get(t)!==f||v!==f+countSmall||v<=seed)throw Error("Bad actual proof row "+k+"/"+j);
        add(a,v-1);seed=v;actualRows++;
      }
      previousEnd+=values.length;
      const claim="theorem stage"+k+" : "+seed+" ≤ (step "+k+")^["+previousEnd+"] 1";
      if(!source.includes(claim)||previousEnd>850)throw Error("Literal stage conclusion disagrees");
      stages.push({k,start,target:seed,steps:values.length,spent:previousEnd});
    }
  }
  if(actualRows!==769||retainedBlocks!==1126||stages.length!==4)throw Error("Wrong column totals");
  const list=[...queries].sort(([a],[b])=>a-b),limit=list.at(-1)[0];
  const root=Math.ceil(Math.sqrt(limit)),base=[],isComposite=new Uint8Array(root+1);
  for(let p=2; p<=root; p++) {
    if(isComposite[p])continue;
    base.push(p);
    for(let j=p*p;j<=root;j+=p)isComposite[j]=1;
  }
  let q=0,count=1;
  while(q<list.length&&list[q][0]<=2) {if(list[q++][1]!==0)throw Error("Unexpected rank at small input");}
  for(let lo=3;lo<=limit+1;lo+=2*width) {
    const length=Math.min(width,Math.floor((limit+1-lo)/2)+1);
    if(length<=0)break;
    const mark=new Uint8Array(length),hi=lo+2*(length-1);
    for(const p of base) {
      if(p===2)continue;
      if(p*p>hi)break;
      let first=Math.max(p*p,Math.ceil(lo/p)*p);
      if(first%2===0)first+=p;
      for(let i=(first-lo)/2;i<length;i+=p)mark[i]=1;
    }
    let i=0;
    while(q<list.length&&list[q][0]<=hi+2) {
      const [x,expected]=list[q++];
      for(;i<length&&lo+2*i<x;i++)count+=1-mark[i];
      if(count!==expected)throw Error("Independent segmented sieve mismatch at "+x+" expected "+expected+" got "+count);
    }
    for(;i<length;i++)count+=1-mark[i];
  }
  if(q!==list.length)throw Error("Some rank points were not independently observed");
  return {stages,certified_rows:actualRows,full_physical_blocks:retainedBlocks,
    separate_checked_terms:scopes,independent_strict_rank_queries:list.length,largest_checked_argument:limit,
    full_canonical_target:"proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.lean",all_equal:true};
}
const fs=require("node:fs"), path=require("node:path");
const source=fs.readFileSync(path.join(__dirname,"OeisA247824.conjecture_2.R2.H2.R1.H1.lean"),"utf8");
const result=replayStockFile(source);
console.log(JSON.stringify(result,null,2));
