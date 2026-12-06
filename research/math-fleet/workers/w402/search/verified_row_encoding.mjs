/** Losslessly recover the original verified distance certificates and prepare their seven canonical files. */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join, dirname } from "node:path";
import { parseInputs, classify, assemble } from "./graph_declarations.mjs";

function recover(clustered,distance,meta){
 const namespace="Erdos64BoundedCycles.LocalDistance"+distance;
 const marker="namespace "+namespace+"\n",last="end "+namespace+"\n",left=clustered.indexOf(marker),right=clustered.indexOf(last,left);
 if(left<0||right<left)throw Error("missing certificate namespace");
 const src=clustered.slice(left,right+last.length);
 const field=(bits,width,i)=>(bits>>BigInt(width*i))&((1n<<BigInt(width))-1n);
 const literals=(from,to)=>[...src.slice(src.indexOf(from),src.indexOf(to,src.indexOf(from)+1)).matchAll(/^\s*(0x[0-9a-f]+)$/gm)].map(m=>BigInt(m[1]));
 const packs=literals("private def rowDataPage","private def rowBlock"),begin=src.indexOf("private def rowBlock"),decoder=src.slice(begin,src.indexOf("\n\n",begin));
 const group=Number(decoder.match(/rowDataPage \(i\/(\d+)\)/)[1]),pw=Number(decoder.match(/offsets >>> \((\d+)\*slot\)/)[1]),sw=Number(decoder.match(/packed >>> \((\d+)\*slot\)/)[1]),wordOffset=sw*group+pw*(group+1);
 if(packs.length!==meta.lookup.row_pages)throw Error("page count changed");
 let sizes=0n,blockData=0n;const starts=[0n];
 const count=meta.lookup.blocks;
 for(let i=0;i<count;i++){
  const slot=i%group,p=packs[Math.floor(i/group)],offsets=p>>BigInt(sw*group),lo=field(offsets,pw,slot),hi=field(offsets,pw,slot+1),span=hi-lo,last=starts.at(-1);
  if(span<=0n)throw Error("empty numbered block");
  const data=(p>>(BigInt(wordOffset)+lo))&((1n<<span)-1n);
  sizes|=field(p,sw,slot)<<BigInt(sw*i);blockData|=data<<last;starts.push(last+span);
 }
 const ow=starts.at(-1).toString(2).length;
 let offsets=0n;starts.forEach((v,i)=>{offsets|=v<<BigInt(ow*i)});
 const lit=x=>"0x"+x.toString(16), typebits=n=>lit(1n<<BigInt(n));
 const rows=`private def blockSizes : ℕ := ${lit(sizes)}\n\nprivate def blockOffsets : ℕ := ${lit(offsets)}\n\nprivate def blockData : ℕ := ${lit(blockData)}\n\nprivate def rowBlock (i : ℕ) : ℕ × ℕ :=\n  let first := (blockOffsets >>> (${ow}*i)) % ${typebits(ow)}\n  let next := (blockOffsets >>> (${ow}*(i+1))) % ${typebits(ow)}\n  ((blockSizes >>> (${sw}*i)) % ${typebits(sw)},\n    (blockData >>> first) % (2^(next-first)))\n\n`;
 let body=src.replace(/private def rowDataPage [\s\S]*?(?=private def base(?:Data|Page) )/,()=>rows);
 for(const u of meta.lookup.uniform){
  const name=u.name,pg="private def "+name+"Page ",fn="private def "+name+" (",ds=literals(pg,fn);
  let data=0n;ds.forEach((v,i)=>{data|=v<<BigInt(u.stride*u.width*i)});
  const from=body.indexOf(pg),tail=body.indexOf("\n\n",body.indexOf(fn,from));if(from<0||tail<0)throw Error("missing "+name);
  body=body.slice(0,from)+"private def "+name+"Data : ℕ := "+lit(data)+"\n\nprivate def "+name+" (i : ℕ) : ℕ :=\n  ("+name+"Data >>> ("+u.width+"*i)) % "+typebits(u.width)+body.slice(tail);
 }
 return "import ExplicitGraphCore\n\n"+body+"\n#print axioms "+namespace+".complete\n";
}

function decodeRows(source){
 const lit=n=>BigInt(source.match(new RegExp("^private def "+n+" : ℕ := (0x[0-9a-f]+)$","m"))[1]);
 const bits=(v,w,i=0n)=>(v>>BigInt(i))&((1n<<BigInt(w))-1n);
 const starts=lit("blockOffsets"),sizes=lit("blockSizes"),payload=lit("blockData");
 const ow=Number(source.match(/let first := \(blockOffsets >>> \((\d+)\*i\)/)[1]),sw=Number(source.match(/blockSizes >>> \((\d+)\*i\)/)[1]);
 const total=Number(source.match(/_conclude \(total := (\d+)\)/)[1]);let rowList=[];
 for(let b=0;b<Math.ceil(total/16);b++){
  const first=bits(starts,ow,ow*b),length=bits(starts,ow,ow*(b+1))-first,block=bits(payload,length,first),desc=bits(sizes,sw,sw*b);const k=desc&15n;let loc=0;
  for(let slot=0;slot<16&&rowList.length<total;slot++){
   const real=Number(bits(desc,k,4n+k*BigInt(slot))),raw=bits(block,real,loc);loc+=real;
   let v=raw,head=0;
   const zeros=()=>{let count=0;while(!(v&1n)){v>>=1n;head++;if(++count>256)throw Error("unterminated length");}v>>=1n;head++;return count;};
   const n=21-zeros(),gamma=zeros(),count=Number((1n<<BigInt(gamma))+bits(v,gamma)-1n);v>>=BigInt(gamma);head+=gamma;
   const delta=[],positions=[];let next=0;
   for(let i=0;i<count;i++){const p=Number(v&255n);if(p<next||p>=n*(n-1)/2)throw Error("non-canonical edge changes");positions.push(p);delta.push(p-next);next=p+1;v>>=8n;}
   rowList.push({raw,head,n,count,delta,positions,tail:v,base:bits(raw,head)});
  }
 }return rowList;
}

function packExplicitRows(src,rows){
 const len=v=>v===0n?1:v.toString(2).length, bm=w=>(1n<<BigInt(w))-1n;
 const score=new Map();
 for(const r of rows){const c=score.get(r.count)??Array(8).fill(0);for(let k=0;k<8;k++)c[k]+=r.delta.reduce((v,x)=>v+(x>>k)+1+k,0);score.set(r.count,c);}
 const widths=new Map([...score].map(([n,c])=>[n,c.indexOf(Math.min(...c))]));let plan=0n;for(const [n,w]of widths)plan|=BigInt(w)<<BigInt(3*n);
 let payload=0n,index=0n,desc=[],starts=[];
 for(let begin=0;begin<rows.length;begin+=16){
  let block=0n,sum=0;const lengths=[];
  for(const r of rows.slice(begin,begin+16)){
   let pos=r.head,word=r.base,k=widths.get(r.count);
   for(const gap of r.delta){const q=gap>>k;word|=1n<<BigInt(pos+q);pos+=q+1;word|=BigInt(gap&((1<<k)-1))<<BigInt(pos);pos+=k;}
   word|=r.tail<<BigInt(pos);
   let rem=word>>BigInt(r.head),last=0,restored=0n;
   for(let i=0;i<r.count;i++){let q=0;while(!(rem&1n)){rem>>=1n;if(++q>210)throw Error("overlong gap");}rem>>=1n;let v=last+(q<<k)+Number(rem&bm(k));rem>>=BigInt(k);if(v!==r.positions[i])throw Error("edge changed");restored|=BigInt(v)<<BigInt(i*8);last=v+1;}
   const raw=r.base|((restored|(rem<<BigInt(8*r.count)))<<BigInt(r.head));
   if(raw!==r.raw)throw Error("reconstructed row differs");
   const size=len(word);lengths.push(size);block|=word<<BigInt(sum);sum+=size;
  }
  const w=Math.ceil(Math.log2(Math.max(...lengths)+1));let d=BigInt(w);lengths.forEach((n,i)=>d|=BigInt(n)<<BigInt(4+w*i));desc.push(d);
  starts.push(index);payload|=block<<index;index+=BigInt(len(block));
 }
 starts.push(index);
 const pack=(xs,w)=>{let v=0n;for(let i=xs.length-1;i>=0;i--)v=(v<<BigInt(w))|xs[i];return v;};
 const sw=Math.max(...desc.map(len)),ow=len(index),lit=x=>"0x"+x.toString(16);
 const decoder=`private def blockSizes : ℕ := ${lit(pack(desc,sw))}\n\nprivate def blockOffsets : ℕ := ${lit(pack(starts,ow))}\n\nprivate def blockData : ℕ := ${lit(payload)}\n\nprivate def rowBlock (i : ℕ) : ℕ × ℕ :=\n  let first := (blockOffsets >>> (${ow}*i)) % ${lit(1n<<BigInt(ow))}\n  let next := (blockOffsets >>> (${ow}*(i+1))) % ${lit(1n<<BigInt(ow))}\n  ((blockSizes >>> (${sw}*i)) % ${lit(1n<<BigInt(sw))},\n    (blockData >>> first) % (2^(next-first)))\n\n`;
 const numerical=`/-- Restore the increasing eight-bit edge labels of one row. The quotient
counts complete intervals and the following low bits select the position. -/
private def restoreLabels (width : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bits => bits
  | count+1, first, bits =>
      let quotient := leadingZeroBits 211 bits
      let low := bits >>> (quotient+1)
      let label := first + (quotient <<< width) + low % 2^width
      label ||| (restoreLabels width count (label+1) (low >>> width) <<< 8)

private def restoreWord (bits : ℕ) : ℕ :=
  let gap := leadingZeroBits 22 bits
  let part := bits >>> (gap+1)
  let width := leadingZeroBits 64 part
  let count := (variableField part).1
  let prefixSize := gap + 2*width + 2
  let labelWidth := (${lit(plan)} >>> (3*count)) % 8
  bits % 2^prefixSize ||| (restoreLabels labelWidth count 0 (bits >>> prefixSize) <<< prefixSize)

`;
 let out=src.replace(/private def blockSizes : ℕ := [\s\S]*?(?=private def baseData : ℕ)/,()=>decoder);
 out=out.replace("private def fields (i : ℕ)",numerical+"private def fields (i : ℕ)").replace("(finiteRowWord block (i%16))","(restoreWord (finiteRowWord block (i%16)))");return {source:out,widths:[...widths],rows:rows.length,packed_bits:Number(index)};
}

function packBases(src,rows,group=16){
 const orig=src.match(/private def baseData : ℕ := (0x[0-9a-f]+)\n\nprivate def base \(i : ℕ\) : ℕ :=\n  \(baseData >>> \((\d+)\*i\)\) % 0x[0-9a-f]+\n\n/);if(!orig)throw Error("missing original bases");
 const raw=BigInt(orig[1]),w=Number(orig[2]),count=Math.ceil(rows/32),low=(1n<<BigInt(w))-1n,n=Array.from({length:count},(_,i)=>(raw>>BigInt(w*i))&low);
 const pack=(a,width)=>a.reduceRight((v,x)=>(v<<BigInt(width))|BigInt(x),0n);
 const centers=[],starts=[],changes=[];
 for(let first=0;first<n.length;first+=group){
  const values=n.slice(first,first+group);let center=0n;
  for(let bit=0;bit<w;bit++){const b=1n<<BigInt(bit);if(2*values.filter(x=>(x&b)!==0n).length>values.length)center|=b;}
  centers.push(center);
  for(const x of values){
   starts.push(changes.length);
   const diff=x^center;
   for(let bit=0;bit<w;bit++)if(diff&(1n<<BigInt(bit)))changes.push(bit);
  }
 }
 starts.push(changes.length);
 const off=Math.max(1,Math.ceil(Math.log2(changes.length+1))),c=pack(centers,w),o=pack(starts,off),delta=pack(changes,8),mask=(1n<<BigInt(off))-1n;
 for(let i=0;i<n.length;i++){
  const begin=(o>>BigInt(off*i))&mask,end=(o>>BigInt(off*(i+1)))&mask;let v=(c>>BigInt(w*Math.floor(i/group)))&low;
  for(let j=begin;j<end;j++){const bit=(delta>>(8n*j))&255n;v^=1n<<bit;}
  if(v!==n[i])throw Error("reconstructed basis differs");
 }
 const lit=x=>"0x"+x.toString(16);
 const base=`/-- A group of nearby graph bases shares a coordinatewise majority graph.
Only the symmetric difference from that graph is stored for each basis. -/
private def baseCenters : ℕ := ${lit(c)}

private def baseStarts : ℕ := ${lit(o)}

private def baseChanges : ℕ := ${lit(delta)}

private def base (i : ℕ) : ℕ :=
  let first := (baseStarts >>> (${off}*i)) % ${lit(1n<<BigInt(off))}
  let past := (baseStarts >>> (${off}*(i+1))) % ${lit(1n<<BigInt(off))}
  let center := (baseCenters >>> (${w}*(i/${group}))) % ${lit(1n<<BigInt(w))}
  Nat.xor center (explicitChanges (past-first) (baseChanges >>> (8*first)))

`;
 return {source:src.replace(orig[0],()=>base),bases:count,shared_bases:centers.length,changed_edges:changes.length};
}

function factorRoutes(body) {
 const literal=/\[(?:\d+,){2,}\d+\]/g;
 return body.replace(/^(namespace W402\.Distance(?:10|11|12|13)\n)([\s\S]*?)(^end W402\.Distance(?:10|11|12|13)\b)/gm,(all,head,inner,end)=>{
  const a=inner.indexOf("private def row0"),b=inner.indexOf("\nprivate def",inner.lastIndexOf("private def row")+1);if(a<0||b<0)throw Error("long row region not found");
  const region=inner.slice(a,b);const counts=new Map();for(const [v]of region.matchAll(literal))counts.set(v,(counts.get(v)||0)+1);
  const candidates=[...counts].sort((x,y)=>(y[0].length-7)*(y[1]-1)-(x[0].length-7)*(x[1]-1));
  const names=new Map();let gen="";for(const [path,n]of candidates){
   const name="route"+names.size,line="private def "+name+" : List ℕ := "+path+"\n\n";
   if((path.length-name.length)*n<=line.length+12)continue;
   names.set(path,name);gen+=line;
  }
  const rebuilt=region.replace(literal,k=>names.get(k)||k);
  const restored=rebuilt.replace(/\broute\d+\b/g,id=>[...names].find(([,n])=>n===id)?.[0]??id);if(restored!==region)throw Error("route factoring failed to reproduce original");
  return head+inner.slice(0,a)+gen+rebuilt+inner.slice(b)+end;
 });
}

function factorGeodesics(source){
 return source.replace(/^(namespace W402\.Distance(?:10|11|12|13)\n)([\s\S]*?)(^end W402\.Distance(?:10|11|12|13)\b)/gm,(whole,head,body,end)=>{
  const from=body.indexOf("private def row0"),to=body.indexOf("\nprivate def",body.lastIndexOf("private def row")+1);
  const region=body.slice(from,to),regex=/\[\(\d+,\d+\)(?:,\(\d+,\d+\))*\]/g;
  const edges=[...region.matchAll(regex)].map(m=>({text:m[0],items:m[0].match(/\(\d+,\d+\)/g),cost:m[0].length,expr:m[0]}));
  const candidates=new Map();for(const {items} of edges)for(let size=3;size<=items.length;size++){const key=items.slice(0,size).join(",");candidates.set(key,size);}
  const defs=[], expansion=new Map();
  for(;;){
   const name="pathEdges"+defs.length;let best=null;
   for(const [prefix,size]of candidates){
    const line="private def "+name+" : EdgeList := ["+prefix+"]\n\n";let savings=-line.length,changed=[];
    for(const r of edges)if(r.items.slice(0,size).join(",")===prefix){
     const expr=r.items.length===size?name:"("+name+" ++ ["+r.items.slice(size).join(",")+"])";
     if(expr.length<r.cost){savings+=r.cost-expr.length;changed.push([r,expr]);}
    }
    if(!best||savings>best.savings)best={savings,changed,line,prefix};
   }
   if(!best||best.savings<24)break;
   defs.push(best.line);expansion.set("pathEdges"+expansion.size,best.prefix);candidates.delete(best.prefix);for(const [r,expr] of best.changed){r.cost=expr.length;r.expr=expr;}
  }
  for(const row of edges){
   if(row.expr===row.text)continue;
   const m=row.expr.match(/^\((pathEdges\d+) \+\+ \[([^\]]+)\]\)$/);
   const restored=m ? "["+expansion.get(m[1])+","+m[2]+"]" : "["+expansion.get(row.expr)+"]";
   if(restored!==row.text)throw Error("compressed positive edge list changed");
  }
  let i=0;const compact=region.replace(regex,()=>edges[i++].expr);
  if(i!==edges.length)throw Error("missing geodesic row");
  let result=body.slice(0,from)+defs.join("")+compact+body.slice(to);
  let start=result.indexOf("private theorem batch");
  while(start>0){const option=result.slice(0,start).match(/(?:^|\n)(set_option[^\n]+ in\n)$/);if(!option)break;start-=option[1].length;}if(start<0)throw Error("missing finite batches");
  const abbreviations="private abbrev rowHolds (i : ℕ) := guardedRowValid db guard 21 i = true\n\nprivate abbrev ValidRange (start size : ℕ) := ∀ j : Fin size, rowHolds (start+j.val)\n\n";
  result=result.slice(0,start)+abbreviations+result.slice(start).replace(/∀ j : Fin (\d+), guardedRowValid db guard 21 \((\d+)\+j.val\) = true/g,(_,n,a)=>"ValidRange "+a+" "+n).replaceAll("(P := fun i => guardedRowValid db guard 21 i = true)","(P := rowHolds)");
  return head+result+end;
 });
}

function makeVerified(growth,rootFile,second,originalModules,compress){
 const rawModules=originalModules.map((source,i)=>{
  const transformed=compress(source);
  return transformed.length<source.length?transformed:source;
 });
 const section=(source,ns)=>{const start="namespace "+ns+"\n",end="end "+ns+"\n";const i=source.indexOf(start),j=source.indexOf(end,i);if(i<0||j<i)throw Error("missing namespace "+ns);return source.slice(i,j+end.length).trimEnd();};
 const source=[growth[0],second];for(let pos=2;pos<=6;pos++){
  const input=growth[pos],line=input.slice(0,input.indexOf("\n"));
  const theorem=input.slice(input.indexOf("theorem OMA.solution")).replaceAll("GrowthDistance","LocalDistance").replaceAll("near independent smaller","near");
  let support="";
  if(pos===6){const start=input.indexOf("namespace W402\n"),stop=input.indexOf("namespace Erdos64BoundedCycles.GrowthDistance6");if(start<0||stop<start)throw Error("missing long-distance geometry");support=input.slice(start,stop).trimEnd()+"\n\n";}
  const selected=pos===6?[6,7,8,9]:[pos];
  const description=pos===6?"The finite and geometric arguments for marked vertices at distance at least six.":"The finite certificate for marked vertices at distance "+pos+".";
  source.push(line+"\n\n/-! "+description+" -/\n\n"+support+selected.map(d=>section(rawModules[d-2],"Erdos64BoundedCycles.LocalDistance"+d)).join("\n\n")+"\n\n"+theorem);
 }
 const parts=parseInputs(growth),plan=classify(source,parts);
 plan.maths=new Set([...plan.maths].filter(name=>plan.leaves.some(s=>s.has(name))));
 const files=assemble(source,parts,plan);
 const begin=files[0].indexOf("namespace OMA.");
 if(begin<0)throw Error("missing reduction");
 files[0]=files[0].slice(0,begin)+rootFile.slice(rootFile.indexOf("namespace OMA."));
 files[6]=factorGeodesics(factorRoutes(files[6]));
 return {files,maths:[...plan.maths],support:plan.leaves.map(s=>[...s])};
}

const [worker, destination] = process.argv.slice(2);
assert.ok(worker && destination, "expected worker and destination");
const read = path => readFileSync(join(worker, path), "utf8");
const readJson = path => JSON.parse(read(path));
const sha = data => createHash("sha256").update(data).digest("hex");
const spec = readJson("checker/verified-stock-packet.json");
const growthManifest = readJson("checker/growth-packet.json");
const clustered = readJson("checker/clustered-positions.json");
const growth = growthManifest.files.map(entry => {
 const source = read(entry.source);
 assert.equal(sha(source), entry.sha256);
 return source;
});
const records = [];
const original = spec.inputs.map(input => {
 const source = recover(read(input.clustered), input.distance,
  clustered.targets.find(row => row.distance === input.distance));
 assert.equal(sha(source), input.sha256);
 assert.equal(Buffer.byteLength(source), input.bytes);
 assert.equal(source, read(input.path));
 return source;
});
function compress(source) {
 const rows = decodeRows(source);
 const recoded = packExplicitRows(source, rows);
 const encoded = packBases(recoded.source, rows.length);
 records.push({original_sha256: sha(source), verified_rows: rows.length, bases: encoded.bases,
  shared_bases: encoded.shared_bases, basis_changes: encoded.changed_edges,
  recoded_sha256: sha(encoded.source), recoded_bytes: Buffer.byteLength(encoded.source)});
 return encoded.source;
}
const result = makeVerified(growth, read(spec.parent_reduction_source), read(spec.second_reduction_source), original, compress);
assert.equal(records.reduce((s, row) => s + row.verified_rows, 0), spec.replay.rows);
assert.equal(result.maths.length, spec.replay.verified_misc_math_helpers);
for (const file of spec.files) {
 const raw = Buffer.from(result.files[file.index]);
 assert.equal(sha(raw), file.sha256);
 assert.equal(raw.length, file.bytes);
 assert.ok(raw.length <= 512 * 1024);
 const target = join(destination, file.path);
 mkdirSync(dirname(target), {recursive: true});
 writeFileSync(target, raw);
}
console.log(JSON.stringify({inputs: records, files: spec.files, shared_theorems: result.maths}, null, 2));
