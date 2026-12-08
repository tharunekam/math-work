"use strict";
function symbols(h,emit) {
  if(h[0]===0){emit(0,64);return;}
  if(h[0]===3){emit(0,65);emit(1,h[1]);return;}
  if(h[0]===1){emit(0,h[1].length);for(const key of h[1])emit(1,key);return;}
  if(h[0]!==2)throw Error("unknown hint node");
  emit(0,65+h[2].length);emit(1,h[1]);for(const child of h[2])symbols(child,emit);
}
function makeBooks(hints) {
  const histogram=[new Map(),new Map()];
  for(const [,h] of hints)symbols(h,(g,v)=>histogram[g].set(v,(histogram[g].get(v)||0)+1));
  return histogram.map(f=>{
    const queue=[...f].map(([v,n])=>({v,n,lo:v})),take=()=>{queue.sort((a,b)=>a.n-b.n||a.lo-b.lo);return queue.shift();};
    while(queue.length>1){const a=take(),b=take();queue.push({a,b,n:a.n+b.n,lo:Math.min(a.lo,b.lo)});}
    const entries=[];
    function visit(t,d){if("v" in t)entries.push([Math.max(1,d),t.v]);else{visit(t.a,d+1);visit(t.b,d+1);}}
    visit(queue[0],0);entries.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const counts=Array(entries.at(-1)[0]+1).fill(0);for(const [d] of entries)counts[d]++;
    let code=0,at=0,codes=new Map();
    for(let d=1;d<counts.length;d++){code*=2;for(let i=0;i<counts[d];i++)codes.set(entries[at++][1],(code++).toString(2).padStart(d,"0"));}
    return {counts:counts.slice(1),values:entries.map(x=>x[1]),codes};
  });
}
function pack(h,books){
  const parts=[];symbols(h,(g,k)=>parts.push(books[g].codes.get(k)));const bits=parts.join("");
  let n=1n;for(let i=bits.length-1;i>=0;i--)n=(n<<1n)+BigInt(bits[i]);
  return {hex:"0x"+n.toString(16),bits:bits.length};
}
function unpack(hex,books){
  let n=BigInt(hex);
  function read(g){let offset=0,prefix=0;const b=books[g];for(const size of b.counts){
    if(n<=1n)throw Error("truncated hint");prefix=prefix*2+Number(n&1n);n>>=1n;
    if(prefix<size)return b.values[offset+prefix];prefix-=size;offset+=size;
  }throw Error("unknown symbol");}
  function one(){const tag=read(0);
    if(tag<=45)return [1,Array.from({length:tag},()=>read(1))];
    if(tag===64)return [0];if(tag===65)return [3,read(1)];
    if(tag<66||tag>69)throw Error("bad tag");const key=read(1);return [2,key,Array.from({length:tag-65},one)];
  }
  const h=one();if(n!==1n)throw Error("trailing bits");return h;
}
function build(donor,physical,rawFrag,inherit,hintLogic,hints,words,keys) {
  const tag="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def wordBucket0";
  const lo=donor.indexOf(tag),hi=donor.indexOf("end OMA.Erdos142.Omission",lo);
  const start=donor.indexOf("namespace OMA.Erdos142.Omission\n\ndef readAPs");
  if(lo<0||hi<0||start<0)throw Error("donor boundaries");
  const bits=rawFrag.slice(0,rawFrag.indexOf("structure TreeAlphabet")),family=rawFrag.slice(rawFrag.indexOf("def sharedBounds"));
  const books=makeBooks(hints),show=b=>"⟨["+b.counts.join(",")+"], #["+b.values.join(",")+"]⟩";
  const model="private def hintsAlphabet : HintAlphabet := ⟨"+books.map(show).join(",\n  ")+"⟩\n"+
    "private def allAPKeys : List Nat := ["+keys.join(",")+"]\n"+
    "private def checkedHints (e : Entry) (ok : hintedAccepted hintsAlphabet allAPKeys e = true) : ProvedWord := useHints hintsAlphabet allAPKeys e ok\n";
  const common=inherit+"\n"+bits+"\n"+family+"\n"+hintLogic+"\n"+model;
  const scoped="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n";
  const entries=[],indices=new Map(),ordered=hints.slice().sort((a,b)=>a[0]-b[0]);
  const depth=h=>h[0]!==2?1:1+Math.max(...h[2].map(depth));let bitCount=0,digits=0;
  for(let i=0;i<ordered.length;i++){
    const [w,h]=ordered[i],v=pack(h,books);if(JSON.stringify(unpack(v.hex,books))!==JSON.stringify(h))throw Error("round trip mismatch");
    entries.push({word:w,at:i,bitCount:v.bits,depth:depth(h),literal:"checkedHints ⟨"+w+", "+depth(h)+", "+v.hex+"⟩ (by decide +kernel)"});
    indices.set(w,i);bitCount+=v.bits;digits+=v.hex.length-2;
  }
  const groupSize=16,banks=[];
  for(let i=0;i<entries.length;i+=groupSize)banks.push(scoped+"private def bank"+i/groupSize+" : List ProvedWord := [\n"+
    entries.slice(i,i+groupSize).map(x=>"  "+x.literal).join(",\n")+"\n]\n");
  const sorted=words.slice().sort((a,b)=>a[0]-b[0]);if(sorted.length!==2892)throw Error("incomplete left set");
  let tree=[];
  for(let i=0;i<sorted.length;i+=8){
    const ids=new Set();for(const [w,c] of sorted.slice(i,i+8)){
      if(!indices.has(c)||(w%32768&c%32768)!==c%32768||(Math.floor(w/32768)&Math.floor(c/32768))!==Math.floor(c/32768))
        throw Error("invalid hereditary implication");
      ids.add(indices.get(c));
    }
    const refs=[...ids].map(q=>"(bank"+Math.floor(q/groupSize)+","+q%groupSize+")");
    tree.push({first:sorted[i][0],text:"(chosenBounds ["+refs.join(",")+"])"});
  }
  while(tree.length>1){const next=[];
    for(let i=0;i<tree.length;i+=2){const l=tree[i],r=tree[i+1];
      next.push(r?{first:l.first,text:"(fork "+r.first+"\n"+l.text+"\n"+r.text+")"}:l);}
    tree=next;
  }
  const src=donor.slice(0,lo)+common+banks.join("\n")+"\n"+scoped+"def completeCatalogue : Dictionary :=\n"+tree[0].text+"\n\n"+donor.slice(hi);
  const order=entries.slice().sort((a,b)=>a.bitCount-b.bitCount),samples=[];
  for(const d of [1,4,7])samples.push(order.find(x=>x.depth>=d&&!samples.some(y=>y.at===x.at)));
  const smoke=physical+"\n"+donor.slice(start,lo)+common+samples.map(v=>scoped+
    "def physicalHintExample"+v.at+" : ProvedWord := "+v.literal+"\n#print axioms OMA.Erdos142.Omission.physicalHintExample"+v.at).join("\n")+"\nend OMA.Erdos142.Omission\n";
  return {source:src,smoke,model:books.map(b=>({counts:b.counts,values:b.values})),report:{left_words:sorted.length,cores:entries.length,
    encoded_bits:bitCount,hex_digits:digits,core_banks:banks.length,physical_catalog:keys.length,samples:samples.map(v=>[v.at,v.word,v.depth,v.bitCount])}};
}
module.exports={symbols,makeBooks,pack,unpack,build};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const [donor,physical,rawFragment,inherited,hintFragment,hintDir,assignment,bank,output,smokeFile]=process.argv.slice(2);
  const read=f=>fs.readFileSync(f,"utf8");
  const rows=f=>read(f).trim().split("\n").map(JSON.parse);
  const hints=fs.readdirSync(hintDir).filter(f=>/^cores-\d+\.jsonl$/.test(f)).flatMap(f=>rows(path.join(hintDir,f)));
  const prepared=build(...[donor,physical,rawFragment,inherited,hintFragment].map(read),hints,rows(assignment),JSON.parse(read(bank)));
  fs.writeFileSync(output,prepared.source);fs.writeFileSync(smokeFile,prepared.smoke);
  console.log(JSON.stringify(prepared.report));
}
