"use strict";
/** Read only Lean source declarations, without the hint encoder, original matching trees or core rankings. */
function readPhysicalCatalogue(source) {
  const range=(a,b)=>{const start=source.indexOf(a),end=source.indexOf(b,start+a.length);
    if(start<0||end<0)throw Error("missing source declaration "+a);
    return source.slice(start,end);};
  const nums=s=>s.split(",").filter(Boolean).map(Number);
  const books=Array.from(range("private def hintsAlphabet","private def allAPKeys").matchAll(/⟨\[([\d,]+)\], #\[([\d,]+)\]⟩/g),m=>{
    const codes=new Map(),lengths=nums(m[1]),values=nums(m[2]);let code=0,index=0;
    for(let length=1;length<=lengths.length;length++){
      code*=2;
      for(let i=0;i<lengths[length-1];i++)codes.set((code++).toString(2).padStart(length,"0"),values[index++]);
    }
    if(index!==values.length||code!==2**lengths.length)throw Error("invalid complete prefix alphabet");
    return codes;
  });
  if(books.length!==2)throw Error("expected two physical alphabets");
  const keys=nums(range("private def allAPKeys","private def checkedHints").match(/:= \[([\d,]+)\]/)[1]);
  const banks=[];
  for(const m of range("private def bank0","def completeCatalogue").matchAll(/private def bank(\d+) : List ProvedWord := \[([\s\S]*?)\n\]/g)){
    if(+m[1]!==banks.length)throw Error("bank numbering changed");
    banks.push(Array.from(m[2].matchAll(/checkedHints ⟨(\d+), (\d+), (0x[0-9a-f]+)⟩ \(by decide \+kernel\)/g),x=>({word:+x[1],depth:+x[2],hex:x[3]})));
  }
  const dictionary=range("def completeCatalogue","end OMA.Erdos142.Omission").split(":=")[1];
  const lex=dictionary.match(/chosenBounds|fork|bank\d+|\d+|[()[\],]/g);let ix=0;
  const take=t=>{if(lex[ix++]!==t)throw Error("unexpected dictionary token "+t);};
  function parse(){
    take("(");
    if(lex[ix++]==="fork"){
      const split=Number(lex[ix++]),left=parse(),right=parse();take(")");return {split,left,right};
    }
    take("[");const choices=[];
    while(lex[ix]!=="]"){
      if(choices.length)take(",");take("(");const b=Number(lex[ix++].slice(4));take(",");
      const k=Number(lex[ix++]);take(")");if(!banks[b]?.[k])throw Error("bad core reference");choices.push(banks[b][k].word);
    }
    take("]");take(")");return {choices};
  }
  const routes=parse();if(ix!==lex.length)throw Error("extra dictionary tokens");
  return {books,keys,banks,routes};
}
function decodePhysicalEntry(entry,books){
  const bits=BigInt(entry.hex).toString(2).slice(1).split("").reverse().join("");let at=0;
  const read=b=>{let prefix="";while(at<bits.length&&prefix.length<32){prefix+=bits[at++];if(b.has(prefix))return b.get(prefix);}
    throw Error("invalid physical symbol");};
  function one(fuel){
    if(fuel===0)throw Error("advertised depth is too small");const t=read(books[0]);
    if(t<=45)return [1,Array.from({length:t},()=>read(books[1]))];
    if(t===64)return [0];const key=read(books[1]);if(t===65)return [3,key];
    if(t<66||t>69)throw Error("bad split width");return [2,key,Array.from({length:t-65},()=>one(fuel-1))];
  }
  const hints=one(entry.depth);if(at!==bits.length)throw Error("unused payload");return hints;
}
function expandPhysicalEntry(entry,books,bank){
  const left=new Set(),universe=new Set();
  for(let i=0;i<45;i++)if((BigInt(entry.word)&(1n<<BigInt(i)))!==0n)left.add(i);
  for(let p=45;p<90;p++){
    let forced=false;for(const a of left){const d=p-a;if(left.has(a-d)&&left.has(a-2*d)){forced=true;break;}}
    if(!forced)universe.add(p);
  }
  const ap=key=>[key%90,1+Math.floor(key/90)],keyed=new Map();
  for(const key of bank){
    const [a,d]=ap(key),right=[];let valid=true;
    for(let j=0;j<4;j++){const p=a+j*d;if(p<45){if(!left.has(p))valid=false;}
      else if(universe.has(p))right.push(p);else valid=false;}
    if(valid)keyed.set(key,right);
  }
  function realize(h,live,held,need){
    if(need===0||h[0]===0)return [0];
    if(h[0]===3)return [3,...ap(h[1])];
    if(h[0]===2){
      const points=keyed.get(h[1]);if(!points||points.some(x=>!live.has(x)))throw Error("inactive split");
      const sites=points.filter(x=>!held.has(x)),prior=new Set(held);
      if(sites.length!==h[2].length)throw Error("split child count");
      return [2,...ap(h[1]),sites.map((p,i)=>{
        const childLive=new Set(live);childLive.delete(p);
        const child=realize(h[2][i],childLive,prior,need-1);prior.add(p);return child;
      })];
    }
    const groups=[[],[],[],[],[]],lookup=new Map();
    for(const [key,pts] of keyed){
      if(!pts.every(p=>live.has(p)))continue;
      const sites=pts.filter(p=>!held.has(p));if(!sites.length)continue;
      const row={key,sites};groups[sites.length].push(row);lookup.set(key,row);
    }
    const rows=groups.flat();
    const chosen=[],blocked=new Set();
    for(const row of [...h[1].map(k=>lookup.get(k)).filter(Boolean),...rows]){
      if(row.sites.some(p=>blocked.has(p)))continue;chosen.push(ap(row.key));for(const p of row.sites)blocked.add(p);
      if(chosen.length===need)break;
    }
    if(chosen.length!==need)throw Error("too few disjoint rows");return [1,chosen];
  }
  return realize(decodePhysicalEntry(entry,books),universe,new Set(),Math.max(0,universe.size-17));
}
function inheritedCore(word,routes){
  let node=routes;while(!node.choices)node=word<node.split?node.left:node.right;
  const w=BigInt(word);for(const c of node.choices)if((BigInt(c)&w)===BigInt(c))return c;
  throw Error("catalogue gap at "+word);
}

function makeHalves(n){
  const groups=Array.from({length:n+1},()=>[]),triples=Array.from({length:n},(_,p)=>{
    const masks=[];for(let d=1;3*d<=p;d++)masks.push(2**(p-d)+2**(p-2*d)+2**(p-3*d));return masks;
  });
  function recur(mask,start,size){groups[size].push(mask);for(let p=start;p<n;p++)if(triples[p].every(row=>(mask&row)!==row))recur(mask+2**p,p+1,size+1);}
  recur(0,0,0);return groups;
}
/** Count rank 23 on [0,45) by a separate 22+23 meet in the middle.
 * The local halves enumerate all subsets by largest site. A cross-AP
 * forbids precisely a pair of its left and right physical masks.
 */
function enumerateLeft23(){
  const first=makeHalves(22),last=makeHalves(23),cross=new Map();
  for(let a=0;a<22;a++)for(let d=1;a+3*d<45;d++){
    if(a+3*d<22)continue;let left=0,right=0;
    for(let j=0;j<4;j++){const x=a+j*d;if(x<22)left|=1<<x;else right|=1<<(x-22);}
    if(!cross.has(right))cross.set(right,[]);
    cross.get(right).push(left);
  }
  const result=[],counts=[];
  for(let leftRank=0;leftRank<first.length;leftRank++){
    const lefts=first[leftRank],rights=last[23-leftRank]||[];
    if(!lefts.length||!rights.length)continue;
    const width=Math.ceil(rights.length/32),rows=[];
    for(const [required,leftMasks] of cross){
      const blocked=new Uint32Array(width);let mass=0;
      for(let i=0;i<rights.length;i++)if((rights[i]&required)===required){blocked[i>>>5]|=1<<(i%32);mass++;}
      rows.push({mass,blocked,leftMasks});
    }
    rows.sort((a,b)=>b.mass-a.mass);
    let matches=0;
    for(const mask of lefts){
      const active=[];
      for(const row of rows)if(row.leftMasks.some(required=>(mask&required)===required))active.push(row.blocked);
      for(let k=0;k<width;k++){
        let candidates=-1;
        for(let r=0;candidates&&r<active.length;r++)candidates&=~active[r][k];
        while(candidates){
          const bit=candidates&-candidates,idx=32*k+31-Math.clz32(bit);
          if(idx<rights.length){result.push(mask+2**22*rights[idx]);matches++;}
          candidates&=~bit;
        }
      }
    }
    counts.push({left_rank:leftRank,right_rank:23-leftRank,left_candidates:lefts.length,
      right_candidates:rights.length,matches});
  }
  result.sort((a,b)=>a-b);return {words:result,by_split:counts};
}

"use strict";

/** Derive every AP and omitted-position statement again from board coordinates. */
function verifyOmissionTree(word,goal,interval,tree,caps) {
  const {a,n,cap}=interval;
  if(!Number.isSafeInteger(word)||word<0||word>=2**45||!Number.isInteger(a)||!Number.isInteger(n)||
      a<0||n<0||n>29||a+n>45||cap!==caps[n]||cap>goal)throw Error("invalid root");
  const left=new Set(Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(word/2**i)%2));
  const forced=p=>{for(let d=1;3*d<=p;d++)
    if(left.has(p-d)&&left.has(p-2*d)&&left.has(p-3*d))return true;
    return false;};
  for(const p of left)if(forced(p))throw Error("left progression");
  const live=new Set();
  for(let p=45;p<90;p++)if((p<45+a||p>=45+a+n)&&!forced(p))live.add(p);
  let nodes=0,edges=0,checks=0,maxDepth=0;
  function residual(row,held,missing) {
    edges++;
    if(!Array.isArray(row)||row.length!==2)throw Error("bad row");
    const [start,step]=row;
    if(!Number.isInteger(start)||!Number.isInteger(step)||start<0||step<1||start+3*step>=90)throw Error("nonphysical AP");
    const current=[];
    for(let j=0;j<4;j++) {
      const p=start+j*step;
      checks++;
      if(p<45){if(!left.has(p))throw Error("required left site unavailable");continue;}
      if(!live.has(p)||missing.has(p))throw Error("inactive right site in an omission row");
      if(!held.has(p))current.push(p);
    }
    return current;
  }
  function check(node,budget,held,missing,depth) {
    if(!Array.isArray(node))throw Error("node absent");
    nodes++;maxDepth=Math.max(maxDepth,depth);
    if(node[0]===0){if(node.length!==1||budget>=0)throw Error("unearned leaf");return;}
    if(node[0]===1){
      if(node.length!==2||node[1].length<=budget)throw Error("few disjoint APs");
      const used=new Set();
      for(const row of node[1]) {
        const candidates=residual(row,held,missing);
        if(!candidates.length)throw Error("empty packed edge");
        for(const p of candidates){if(used.has(p))throw Error("collision in matching");used.add(p);}
      }
      return;
    }
    if(node[0]===3){
      if(node.length!==3||residual([node[1],node[2]],held,missing).length)throw Error("unproved complete AP");
      return;
    }
    if(node[0]!==2||node.length!==4)throw Error("unknown omission rule");
    const candidate=residual([node[1],node[2]],held,missing);
    if(!candidate.length||node[3].length!==candidate.length)throw Error("missing branch");
    const chosen=new Set(held);
    for(let k=0;k<candidate.length;k++){
      const p=candidate[k],deleted=new Set(missing);
      deleted.add(p);
      check(node[3][k],budget-1,chosen,deleted,depth+1);
      chosen.add(p);
    }
  }
  check(tree,live.size-(goal-cap)-1,new Set(),new Set(),0);
  return {nodes,physical_progressions:edges,physical_sites:checks,max_depth:maxDepth,live:live.size};
}

const fs=require("node:fs"),crypto=require("node:crypto");
const raw=fs.readFileSync(process.argv[2]),hasher=()=>crypto.createHash("sha256");
const source=raw.toString("utf8"),catalog=readPhysicalCatalogue(source);
const sourceHash=hasher().update(raw).digest("hex"),blob=crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
const exact=enumerateLeft23(),wordsHash=hasher(),treesHash=hasher(),routesHash=hasher();
const used=new Set(),rank={};let nodes=0,aps=0,sites=0,depth=0,inherited=0;
for(const entry of catalog.banks.flat()){
  const tree=expandPhysicalEntry(entry,catalog.books,catalog.keys);
  const v=verifyOmissionTree(entry.word,17,{a:0,n:0,cap:0},tree,[0]);
  nodes+=v.nodes;aps+=v.physical_progressions;sites+=v.physical_sites;depth=Math.max(depth,v.max_depth);
  treesHash.update(JSON.stringify([entry.word,tree])+"\n");
}
for(const word of exact.words){
  const core=inheritedCore(word,catalog.routes);used.add(core);
  wordsHash.update(word+"\n");routesHash.update(JSON.stringify([word,core])+"\n");
  if(word!==core)inherited++;
  const size=BigInt(core).toString(2).split("1").length-1;rank[size]=(rank[size]||0)+1;
}
const report={source_blob:blob,source_sha256:sourceHash,bytes:raw.length,by_split:exact.by_split,
  words_sha256:wordsHash.digest("hex"),routed_words_sha256:routesHash.digest("hex"),trees_sha256:treesHash.digest("hex"),
  banks:catalog.banks.length,cores:catalog.banks.flat().length,ap_bank:catalog.keys.length,
  left_words:exact.words.length,nodes,aps,sites,depth,inherited,used:used.size,rank};
console.log(JSON.stringify(report,null,2));
if(report.left_words!==2892||report.cores!==1983||report.used!==1983||report.nodes!==102024||
   report.aps!==360963||report.sites!==1443852||report.source_sha256!=="e779a0e35095edb2c02edd875ffe1d1fba4380a65218f7fc675cc7b5f83d2d5a"||
   report.trees_sha256!=="5dc1eea85558ebea64e62b3687a82f760181f4c753cd51115fc3e0f76facfc03")process.exitCode=1;

function reverseBoard(w){
  let reversed=0;for(let j=0;j<45;j++)reversed=2*reversed+Math.floor(w/2**j)%2;
  return reversed;
}
function countTail(w){
  let n=Math.floor(w/2**22),k=0;while(n){k+=n%2;n=Math.floor(n/2);}return k;
}
function verifyOriented(words, dictionary, inheritedCore) {
  const full=new Set(words),seen=new Set(),groups={},bothHigh=[];
  for(const w of words){
    const reversed=reverseBoard(w),k=countTail(w),j=countTail(reversed);
    if(!full.has(reversed)||reverseBoard(reversed)!==w||Math.max(k,j)<12||Math.max(k,j)>14)
      throw Error("failed orientation or physical reflection");
    if(k<12)continue;
    groups[k]=(groups[k]||0)+1;
    for(const u of [w,reversed]){inheritedCore(u,dictionary);seen.add(u);}
    if(j>=12)bothHigh.push(w);
  }
  if(seen.size!==full.size)throw Error("the three finite rank checks missed an input");
  return {suffix_ranks:groups,orientations:Object.values(groups).reduce((s,k)=>s+k,0),
    words_covered:seen.size,eligible_in_both_directions:bothHigh.length};
}
const orientation=verifyOriented(exact.words,catalog.routes,inheritedCore); console.log(JSON.stringify(orientation)); if(orientation.orientations!==1899||orientation.words_covered!==2892||orientation.eligible_in_both_directions!==906)process.exitCode=1;
