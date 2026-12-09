import {createHash} from "node:crypto";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
import {gzipSync} from "node:zlib";
import {allOldColors, availableFuture} from "../survivor-subtree-pruning/completion-palette.mjs";



/** Preserve the authenticated W632 traversal. A lower bound skips a branch only when
 * its smallest possible vector is already at least as large as the current best. */
function originalCensus(path) {
  const bytes=readFileSync(path);
  const sha=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  if(sha!=="142afa1a4321b48c4c8416ea3bedc087cf9ecc78")throw Error("different original enumeration");
  const prefix=bytes.toString("utf8").split("function complete(blocks) {")[0].replace(/^import.*$/m,"");
  const original="    function order(rest, prefix) {\n";
  const bounded="    function order(rest, prefix) {\n      if (best !== null && groups[g].length >= 5 && rest.length >= 2) {\n        const fixed = [...tuple, ...prefix];\n        const pending = [rest, ...groups.slice(g + 1)];\n        const lower = inc.map(indices => {\n          let word = 0;\n          for (let j = 0; j < fixed.length; j++) if (indices.includes(fixed[j])) word |= 1 << j;\n          let offset = fixed.length;\n          for (const group of pending) {\n            let count = 0;\n            for (const row of group) if (indices.includes(row)) count++;\n            word |= ((1 << count) - 1) << offset;\n            offset += group.length;\n          }\n          return word;\n        }).sort((a,b) => a-b);\n        if (String.fromCharCode(...lower) >= best) return;\n      }\n";
  if(prefix.split(original).length!==2)throw Error("unexpected canonicalizer");
  const value=prefix.replace(original,bounded).replace("let witness = null;","let witness = null; let actualOrder = null;").replace("witness = tuple.map(","actualOrder = tuple.map(i => blocks[i]); witness = tuple.map(").replace("return [best, witness];","return [best, witness, actualOrder];");
  return Function(value+"\nreturn {extensions,canonical};")();
}

function emitTail(p,engine,allOldColors,archives) {
  const support=p.reduce((a,b)=>a|b,0);
  const paintings=[];
  allOldColors(p,(colors)=>{
    let used=[0,0,0,0,0],code=0;
    for(let i=0;i<p.length;i++){used[colors[i]]|=p[i];code+=colors[i]*8**i;}
    paintings.push({used,code});return false;
  });
  const cache=new Map();
  function allowances(mask){
    if(cache.has(mask))return cache.get(mask);
    const allowed=paintings.map(({used})=>used.reduce((m,occupied,c)=>m|((mask&occupied)?0:1<<c),0));
    cache.set(mask,allowed);return allowed;
  }
  const firstBit=m=>31-Math.clz32(m&-m);
  function outcome(x,y){
    const pair=y!==undefined;
    if((support|x|(y||0))!==4095)return [-1];
    const a=allowances(x),b=pair?allowances(y):null;
    for(let i=0;i<paintings.length;i++){
      if(!a[i]||(pair&&!b[i]))continue;
      if(!pair)return [firstBit(a[i])+8*paintings[i].code];
      let choices=a[i];
      while(choices){
        const bit=choices&-choices;choices^=bit;
        const partner=(x&y)?(b[i]&~bit):b[i];
        if(partner)return [firstBit(partner)+8*firstBit(bit)+64*paintings[i].code];
      }
    }
    const rows=pair?[y,x,...p]:[x,...p];
    const [_,model,order]=engine.canonical(rows);
    const id=archives[rows.length].get(model.join(" "));
    if(id===undefined)throw Error("hard completion outside original archive "+model);
    // Check the relocated row ordering itself before storing it as a Lean witness.
    const width=32-Math.clz32(rows.reduce((a,b)=>a|b,0));
    const cols=Array.from({length:width},(_,v)=>order.reduce((word,line,i)=>word|(((line>>>v)&1)<<i),0)).sort((a,b)=>a-b);
    const rebuilt=order.map((_,i)=>cols.reduce((word,s,v)=>word|(((s>>>i)&1)<<v),0));
    if(rebuilt.join(",")!==model.join(","))throw Error("reconstruction mismatch");
    return [-2,id+(pair?archives[10].size:0),order];
  }
  const first=[];
  for(const extended of engine.extensions(p)){
    const x=extended.at(-1),second=[];
    for(const completed of engine.extensions([x,...p])){
      const y=completed.at(-1);second.push([y,outcome(x,y)]);
    }
    first.push([x,outcome(x),second]);
  }
  return first;
}

function inspectParent(p,tape,counts,ids){
  const check=(rows,out,half)=>{
    const idx=half*3+(out[0]===-1?0:out[0]===-2?2:1);counts[idx]++;
    if(out[0]===-1){if(rows.reduce((a,b)=>a|b,0)===4095)throw Error('false support')}
    else if(out[0]===-2){if(out[2].slice().sort((a,b)=>a-b).join()!==rows.slice().sort((a,b)=>a-b).join())throw Error('not permutation');ids.add(out[1])}
    else {let code=out[0];const used=[0,0,0,0,0];for(const row of rows){const c=code%8;if(c>=5||(used[c]&row))throw Error('wrong palette');used[c]|=row;code=Math.floor(code/8)}}
  };
  for(const [x,one,twos] of tape){const old=[x,...p];check(old,one,0);for(const [y,two]of twos)check([y,...old],two,1);}
}
const sha=value=>createHash("sha256").update(value).digest("hex");
const [source,rankNine,originals,output,chunkText,...extra]=process.argv.slice(2);
if(!source||!rankNine||!originals||!output||!/^\d+$/.test(chunkText)||extra.some(x=>x!=="--emit"))
  throw Error("usage: node terminal-witnesses.mjs ORIGINAL RANK9.json ARCHIVE_DIR OUT CHUNK [--emit]");
const models=JSON.parse(readFileSync(rankNine)).models;
if(sha(models.map(p=>p.join(" ")).join("\n")+"\n")!=="41dc06e735d1cc715712777f9a6bba819b89d6db4901d52b3994c9ea6608f20d")
  throw Error("unexpected input ninth bank");
const engine=originalCensus(source);
const archives={},recordBank=[];
for(const [rank,name,expected,palette]of [
  [10,"rank-ten","088db84796d41a660a1d9af036378a12677513ba063c74bb6387958ba5bc47b2","8b2be15194b10f6ec49a40856e00a5b81fc36beb6e30c61acc4f69606d11b148"],
  [11,"rank-eleven","3a3cfc5ff298698c0d280c71e6bb932e6d4a0e42d8c502201ca25382e8da3832","8b36babaf25b60a50c66c941c012d027809264e8c408abcdd429efeb61971098"]]){
  const bytes=readFileSync(join(originals,name,"models.txt"));
  const codeBytes=readFileSync(join(originals,name,"codes-12.txt"));
  if(sha(bytes)!==expected||sha(codeBytes)!==palette)throw Error("input row or coloring mismatch at "+rank);
  const rows=bytes.toString("utf8").trim().split("\n");
  archives[rank]=new Map(rows.map((r,i)=>[r,i]));
  const codes=codeBytes.toString("utf8").trim().split("\n").map((s,i)=>{
    const [key,value]=s.split(" ");if(Number(key)!==i)throw Error("wrong original index");return value;
  });
  if(codes.length!==rows.length)throw Error("row count mismatch");
  rows.forEach((r,i)=>recordBank.push([recordBank.length,r.split(" ").map(Number),codes[i]]));
}
const active=[],routing=[];
for(const [index,p]of models.entries()){
  const {limit}=availableFuture(p);let ordinary;
  allOldColors(p,(colors,k)=>{
    if(k+limit>5)return false;
    ordinary={colors:k,code:colors.reduce((s,c,j)=>s+c*8**j,0)};return true;
  });
  if(ordinary)routing.push(ordinary);
  else{routing.push({active:active.length});active.push([index,p]);}
}
if(active.length!==27558)throw Error("wrong active count");
const chunk=Number(chunkText), group=active.slice(1000*chunk,1000*(chunk+1));
if(!group.length)throw Error("empty chunk");
mkdirSync(output,{recursive:true});
if(extra.includes("--emit")&&chunk===0){
  writeFileSync(join(output,"terminal-filter.json.gz"),gzipSync(JSON.stringify({
    full:models,active:active.map(a=>a[1]),routing})));
}
const counts=Array(6).fill(0),ids=new Set(),parents=[];
for(const [index,p]of group){
  const tape=emitTail(p,engine,allOldColors,archives);
  inspectParent(p,tape,counts,ids);
  parents.push([index,sha(JSON.stringify(tape))]);
  if(extra.includes("--emit")){
    const seen=new Set();
    for(const [x,one,seconds]of tape)for(const a of [one,...seconds.map(q=>q[1])])if(a[0]===-2)seen.add(a[1]);
    writeFileSync(join(output,"model-"+index+".json.gz"),gzipSync(JSON.stringify({
      index,p,tape,archive:[...seen].sort((a,b)=>a-b).map(id=>recordBank[id])})));
  }
}
const report={chunk,counts,uniqueArchivedModels:ids.size,archive:[...ids].sort((a,b)=>a-b),parents};
const expected=JSON.parse(readFileSync(new URL("./terminal-summary.json",import.meta.url))).blocks[chunk];
if(sha(JSON.stringify(parents))!==expected.orderedWitnessDigestsSHA256||
   JSON.stringify(counts)!==JSON.stringify(expected.caseCounts))throw Error("worker receipt mismatch");
writeFileSync(join(output,"chunk-"+chunk+".json"),JSON.stringify(report)+"\n");
console.log(JSON.stringify({chunk,counts,parents:parents.length,unique:ids.size,hash:sha(JSON.stringify(parents))}));
