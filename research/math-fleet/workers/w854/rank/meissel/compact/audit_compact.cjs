"use strict";

// Reconstruct the arithmetic requirements from the actual one-file submission.
function auditCompact(source) {
  const expected = new Map();
  function expect(x,value,why) {
    if (!Number.isSafeInteger(x) || !Number.isSafeInteger(value) || x<2) throw Error("Bad prime query");
    const old = expected.get(x);
    if (old!==undefined && old!==value) throw Error("Two ranks at "+x+" ("+why+")");
    expected.set(x,value);
  }
  const bound=710000, flag=new Uint8Array(bound+1).fill(1);
  flag[0]=flag[1]=0;
  for(let p=2;p*p<=bound;p++)if(flag[p])for(let k=p*p;k<=bound;k+=p)flag[k]=0;
  const rank=new Uint32Array(bound+1), ps=[];
  for(let p=1;p<=bound;p++){rank[p]=rank[p-1]+flag[p];if(flag[p]&&p<24576)ps.push(p);}
  let primeRows=0;
  const lists=[];
  for(const m of source.matchAll(/^def b(\d+) : List \(ℕ × ℕ\) := rankedFrom (\d+) \[([\d,]+)\]/gm)){
    const id=+m[1],index=+m[2],primes=m[3].split(",").map(Number);
    const correct=ps.filter(p=>Math.floor(p/1024)===id);
    if(index!==primeRows||correct.join(",")!==primes.join(","))throw Error("Encoded prime block "+id);
    lists[id]=primes;primeRows+=primes.length;
  }
  if(lists.length!==23||primeRows!==2618)throw Error("Incomplete prime index");
  let pairBlocks=0,terms=0,centers=0,pairsTotal=0;
  const rough=new Map([...source.matchAll(/^theorem rough_(\d+) : roughFor WheelTableA10425.fast (\d+) (\d+) = (\d+)/gm)].map(m=>[+m[1],[+m[2],+m[3],+m[4]]]));
  for(const m of source.matchAll(/^namespace Anchor(\d+)\n([\s\S]*?)^end Anchor\1\s*$/gm)){
    const x=+m[1], body=m[2];
    const params=body.match(/private abbrev value := currentSum table (\d+) (\d+) (\d+)/);
    const total=body.match(/theorem checked : semiprimePart table test (\d+) (\d+) 0 \((\d+)\+1\) = (\d+)/);
    if(!params||!total||+params[1]!==x||+total[1]!==x)throw Error("Wrong absolute anchor");
    let y=+params[2],z=+params[3],sum=0,index=0;
    if(+total[2]!==y||+total[3]!==z||y**3>x||(y+1)**3<=x||z*z>x||(z+1)**2<=x)throw Error("Bad Meissel parameters");
    for(const c of body.matchAll(/value b(\d+) = (\d+)/g)){
      const j=+c[1]; if(j!==index++)throw Error("Out-of-order quotient block");
      let block=0;
      for(const p of lists[j])if(y<p&&p<=z){
        const q=Math.floor(x/p);if(q>bound)throw Error("Kernel lookup bounds");
        block+=rank[q]-rank[p-1];terms++;
      }
      if(block!==+c[2])throw Error("Quotient subtotal at "+x+"/"+j);
      sum+=block;pairBlocks++;
    }
    if(index!==Math.floor(z/1024)+1||sum!==+total[4])throw Error("Bad semiprime total");
    const ctl=rough.get(x);
    if(!ctl||ctl[0]!==x||ctl[1]!==y)throw Error("Missing Legendre rough count");
    expect(x,ctl[2]+rank[y]-1-sum,"Legendre and pair sum");
    centers++;pairsTotal+=sum;
  }
  const hybrid=source.slice(source.indexOf("namespace W854.Hybrid"),source.indexOf("end W854.Hybrid"));
  const anchors=new Map();
  for(const m of hybrid.matchAll(/theorem a(\d+) \(anchors : AnchorCounts\) : F (\d+) = (\d+) :=\s*anchorToFc \(n := (\d+)\) \(rank := (\d+)\) \(anchors \((\d+),(\d+)\)/g)){
    const [id,i,c,n,k,x,q]=m.slice(1).map(Number);
    if(x!==n-1||Math.floor(n/2)!==i||c!==k+1-2700||q!==k)throw Error("Absolute-to-relative handoff");
    expect(x,k,"anchor handoff");anchors.set(id,{n,c});
  }
  const windows=new Map();
  let prefixes=0;
  for(const m of hybrid.matchAll(/def r(\d+) : List \(ℕ × ℕ\) := \[([^\]]+)\]\s*set_option[^\n]*\ntheorem b(\d+) \(anchors : AnchorCounts\) : Good (\d+) r(\d+)/g)){
    const id=+m[1],a=+m[4];
    if(+m[3]!==id||+m[5]!==id)throw Error("Wrong window index");
    const rows=new Map();
    for(const t of m[2].matchAll(/\((\d+),(\d+)\)/g)){
      const o=+t[1],c=+t[2];rows.set(o,c);
      if(2*(a+o)<24301)throw Error("Small endpoint needs a separate formula");
      expect(2*(a+o)-1,c+2699,"relative mask prefix");prefixes++;
    }
    windows.set(id,{a,rows});
  }
  let requirements=0,numAnchors=0,numMasks=0;const trajectory={};
  for(const k of [16,17,18,19]){
    const values=source.match(new RegExp("def values"+k+" : List ℕ := \\[([0-9,]+)\\]"))[1].split(",").map(Number);
    const begin=source.indexOf("theorem counts"+k+" :"),end=source.indexOf("theorem slope"+k+" :",begin);
    const assertions=source.slice(begin,end);let step=0,prev=1;
    for(const t of assertions.matchAll(/from(Mask|Anchor) \(n := (\d+)\) \(([ab])(\d+) anchors\)(?: (\d+) (\d+))?/g)){
      const n=+t[2],id=+t[4];let got;
      if(n!==k*(prev+1322164)-20868473)throw Error("Incorrect original input");
      if(t[1]==="Mask"){
        const win=windows.get(id),off=+t[5],v=+t[6];
        if(!win||win.a+off!==Math.floor(n/2)||win.rows.get(off)!==v)throw Error("Incorrect mask lookup");
        got=v+2699;numMasks++;
      }else{
        const a=anchors.get(id);if(!a||a.n!==n)throw Error("Incorrect anchor lookup");
        got=a.c+2699;numAnchors++;
      }
      expect(n-1,got,"original slope");
      if(values[step]!==Math.max(prev,Math.min(1748116320732,got+1)))throw Error("Incorrect forward update");
      prev=values[step++];requirements++;
    }
    if(step!==values.length)throw Error("Missing trajectory");
    trajectory[k]={steps:step,terminal:prev};
  }
  if(centers!==64||windows.size!==64||prefixes!==924||pairBlocks!==1099||terms!==118019||requirements!==817)throw Error("Incomplete compact source projection");
  // An independent segmented sieve counts every odd integer up to the final
  // strict rank, without the quotient decomposition or the Lean wheel tables.
  const xs=[...expected.keys()].sort((a,b)=>a-b),max=xs.at(-1),span=65536;
  const marking=new Uint8Array(span);let count=1,cursor=0,oddPositions=0;
  for(let low=3;low<=max;low+=2*span){
    const len=Math.min(span,Math.floor((max-low)/2)+1),hi=low+2*len-2;marking.fill(0,0,len);
    for(const p of ps){
      if(p===2)continue;if(p*p>hi)break;
      let first=Math.max(p*p,Math.ceil(low/p)*p);if(first%2===0)first+=p;
      for(let j=(first-low)/2;j<len;j+=p)marking[j]=1;
    }
    let idx=0;
    while(cursor<xs.length&&xs[cursor]<=hi+1){
      const end=Math.min(len,Math.floor((xs[cursor]-low)/2)+1);
      while(idx<end)count+=1-marking[idx++];
      if(count!==expected.get(xs[cursor]))throw Error("Physical rank mismatch at "+xs[cursor]);
      cursor++;
    }
    while(idx<len)count+=1-marking[idx++];
    oddPositions+=len;
  }
  if(cursor!==xs.length)throw Error("Missed a final endpoint");
  return {centers,encoded_prime_rows:primeRows,semiprime_blocks:pairBlocks,prime_quotient_terms:terms,
    sum_of_semiprime_counts:pairsTotal,segmented_windows:windows.size,relative_prefixes:prefixes,requirements,
    trajectory_from_anchor:numAnchors,trajectory_from_mask:numMasks,trajectory,
    independently_counted_endpoints:xs.length,greatest_inclusive_endpoint:max,
    odd_integers_visited_starting_at_3:oddPositions,physical_final_prime_count:count};
}
if (typeof module!=="undefined") {
  module.exports={auditCompact};
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path");
    const n="OeisA247824.conjecture_2.R2.H2.R1.H1.lean";
    const source=fs.readFileSync(path.join(__dirname,n),"utf8");
    console.log(JSON.stringify(auditCompact(source),null,2));
  }
}
