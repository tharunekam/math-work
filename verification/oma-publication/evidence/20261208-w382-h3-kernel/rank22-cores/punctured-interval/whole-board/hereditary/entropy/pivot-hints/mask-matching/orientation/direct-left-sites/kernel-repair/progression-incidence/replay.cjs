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

function buildRowIndex(keys){const bits=keys.map((_,i)=>1n<<BigInt(i));const byBit=new Map(bits.map((b,i)=>[b,i]));const byKey=new Map(keys.map((k,i)=>[k,i]));const through=Array(90).fill(0n),width=Array(5).fill(0n),right=[];for(const [i,key] of keys.entries()){const a=key%90,d=1+Math.floor(key/90),sites=[a,a+d,a+2*d,a+3*d];if(sites[3]>=90)throw Error("out-of-bounds source key");const R=sites.filter(x=>x>=45);right.push(R);width[R.length]|=bits[i];for(const s of sites)through[s]|=bits[i]}return {keys,bits,byBit,byKey,through,width,right,all:(1n<<BigInt(keys.length))-1n}}
function expandIndexed(entry,hint,db,stats){const w=BigInt(entry.word);let forbidden=0n;for(let d=1n;d<=29n;d++)forbidden|=(w<<d)&(w<<(2n*d))&(w<<(3n*d));let active=db.all,size=0;for(let j=0;j<90;j++){const flag=1n<<BigInt(j);if(j<45){if((w&flag)===0n)active&=~db.through[j]}else if(forbidden&flag)active&=~db.through[j];else size++}const start=db.width.map(x=>x&active);const pairsOf=i=>[db.keys[i]%90,1+Math.floor(db.keys[i]/90)];function trim(groups,site){return [0n,...groups.slice(1).map(x=>x&~db.through[site])]}function hold(groups,site){const mask=db.through[site];return [0n,...[1,2,3,4].map(j=>(groups[j]&~mask)|((groups[j+1]??0n)&mask))]}function loop(h,groups,held,need){stats.nodes++;if(need===0||h[0]===0)return [0];if(h[0]===3)return [3,...pairsOf(db.byKey.get(h[1]))];if(h[0]===2){let id=db.byKey.get(h[1]),bit=db.bits[id];if(!groups.some(x=>x&bit))throw Error("inactive bitset branch");const free=db.right[id].filter(j=>(held&(1n<<BigInt(j)))===0n);if(free.length!==h[2].length)throw Error("bad bitset width");let curr=groups,prior=held;const tiles=free.map((j,index)=>{const ret=loop(h[2][index],trim(curr,j),prior,need-1);curr=hold(curr,j);prior|=1n<<BigInt(j);return ret});return [2,...pairsOf(id),tiles]}let excluded=0n;const picks=[];function take(i){picks.push(pairsOf(i));for(const p of db.right[i])if((held&(1n<<BigInt(p)))===0n){excluded|=db.through[p];stats.markSites++}}let union=groups[1]|groups[2]|groups[3]|groups[4];for(const key of h[1]){const i=db.byKey.get(key);if((union&db.bits[i]&~excluded)!==0n)take(i);if(picks.length===need)break}for(let k=1;k<=4&&picks.length<need;k++){let remains=groups[k]&~excluded;while(remains&&picks.length<need){const b=remains&(-remains);take(db.byBit.get(b));remains=groups[k]&~excluded}}if(picks.length!==need)throw Error("insufficient bitset packing");stats.factors+=picks.length;return [1,picks]}return loop(hint,start,0n,Math.max(0,size-17))}
const fs=require("node:fs");
const crypto=require("node:crypto");
const cat=readPhysicalCatalogue(fs.readFileSync(process.argv[2],"utf8"));
const db=buildRowIndex(cat.keys);
const hash=crypto.createHash("sha256");
const stats={nodes:0,factors:0,markSites:0};
for(const entry of cat.banks.flat()){
    const decoded=decodePhysicalEntry(entry,cat.books);
    const tree=expandIndexed(entry,decoded,db,stats);
    hash.update(JSON.stringify([entry.word,tree])+"\n");
}
const digest=hash.digest("hex");
if(digest!=="5dc1eea85558ebea64e62b3687a82f760181f4c753cd51115fc3e0f76facfc03"||stats.nodes!==102024)throw Error("Wrong physical proof transcript");
console.log(JSON.stringify({cores:cat.banks.flat().length,rows:db.keys.length,trees_sha256:digest,...stats}));
