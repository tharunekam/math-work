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
    const rows=[],degree=new Array(90).fill(0),lookup=new Map();
    for(const [key,pts] of keyed){
      if(!pts.every(p=>live.has(p)))continue;
      const sites=pts.filter(p=>!held.has(p));if(!sites.length)continue;
      for(const p of sites)degree[p]++;
      const row={key,sites,score:0};rows.push(row);lookup.set(key,row);
    }
    for(const row of rows)row.score=row.sites.reduce((s,p)=>s+degree[p],0);
    rows.sort((r,s)=>r.sites.length-s.sites.length||r.score-s.score||r.key-s.key);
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

function staticOrder(keys) {
  const freq=Array(90).fill(0),support=new Map();
  for(const key of keys){
    const a=key%90,d=1+Math.floor(key/90),right=[];
    for(let k=0;k<4;k++)if(a+k*d>=45){right.push(a+k*d);freq[a+k*d]++;}
    support.set(key,right);
  }
  const score=k=>support.get(k).reduce((s,p)=>s+freq[p],0);
  return [...keys].sort((a,b)=>score(a)-score(b)||a-b);
}
function replaceLogic(text,lean) {
  const start=text.indexOf("structure HintAlphabet"),end=text.indexOf("private def hintsAlphabet",start);
  if(start<0||end<0)throw Error("missing hint declarations");
  return text.slice(0,start)+lean.trimEnd()+"\n\n"+text.slice(end);
}
function replaceTables(text,books,keys,byWord) {
  const start=text.indexOf("private def hintsAlphabet"),end=text.indexOf("private def checkedHints",start);
  const show=b=>"⟨["+b.counts.join(",")+"], #["+b.values.join(",")+"]⟩";
  const model="private def hintsAlphabet : HintAlphabet := ⟨"+books.map(show).join(",\n  ")+"⟩\n"+
    "private def allAPKeys : List Nat := ["+keys.join(",")+"]\n";
  let source=text.slice(0,start)+model+text.slice(end);
  return source.replace(/checkedHints ⟨(\d+), (\d+), 0x[0-9a-f]+⟩ \(by decide \+kernel\)/g,
    (_,ws,fuel)=>{const v=byWord.get(+ws);if(!v||+fuel!==v.depth)throw Error("depth changes at "+ws);
      return "checkedHints ⟨"+ws+", "+fuel+", "+v.hex+"⟩ (by decide +kernel)";});
}
function makeFast(primary,smoke,lean,math,encoder,selector) {
  const q=math.readPhysicalCatalogue(primary),keys=staticOrder(q.keys),hints=[];
  for(const entry of q.banks.flat()){
    const prior=math.expandPhysicalEntry(entry,q.books,q.keys);
    const verified=selector.summarize(entry.word,prior,keys,17);
    hints.push([entry.word,verified.hint]);
  }
  const books=encoder.makeBooks(hints),byWord=new Map(),depth=t=>t[0]===2?1+Math.max(...t[2].map(depth)):1;
  for(const [w,h] of hints){
    const code=encoder.pack(h,books);if(JSON.stringify(encoder.unpack(code.hex,books))!==JSON.stringify(h))throw Error("hint encoding");
    byWord.set(w,{depth:depth(h),hex:code.hex});
  }
  return {source:replaceTables(replaceLogic(primary,lean),books,keys,byWord),
          smoke:replaceTables(replaceLogic(smoke,lean),books,keys,byWord)};
}

if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const [primary,three,logic,output,small]=process.argv.slice(2),read=p=>fs.readFileSync(p,"utf8");
  const math={readPhysicalCatalogue,expandPhysicalEntry},encoder=require("../generate-hinted-h3.cjs");
  const result=makeFast(read(primary),read(three),read(logic),math,encoder,require("./select-order.cjs"));
  fs.writeFileSync(output,result.source);fs.writeFileSync(small,result.smoke);
}
