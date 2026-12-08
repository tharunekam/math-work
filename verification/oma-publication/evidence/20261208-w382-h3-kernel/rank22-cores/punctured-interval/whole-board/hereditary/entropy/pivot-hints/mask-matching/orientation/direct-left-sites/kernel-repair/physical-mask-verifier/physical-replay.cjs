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
function comparePhysicalVerifiers(entry, tree, stats) {
 const full=(1n<<90n)-1n, half=(1n<<45n)-1n, word=BigInt(entry.word);
 let bad=0n;for(let d=1n;d<=29n;d++)bad|=(word<<d)&(word<<(2n*d))&(word<<(3n*d));
 const right=Array.from({length:45},(_,i)=>45+i),powers=Array.from({length:90},(_,i)=>1n<<BigInt(i));
 const sites=right.filter(i=>!(bad & powers[i])), initial=(full^half)&~bad;
 const encoded=xs=>xs.reduce((a,i)=>a|powers[i],0n);
 if(initial!==encoded(sites))throw Error("root sets differ");
 function contains(xs,j){stats.list_memberships++;for(const x of xs){stats.list_compares++;if(x===j)return true}return false}
 function bit(mask,j){stats.bit_test++;return (mask&powers[j])!==0n}
 function visible(lookup,u,known,wu,held){
   const [a,d]=lookup,ap=[a,a+d,a+2*d,a+3*d];if(!d||ap[3]>=90)throw Error("invalid arithmetic progression");stats.rows++;
   for(const j of ap){if(j<45&&(word&powers[j])===0n)throw Error("unknown physical left site");}
   const rs=ap.filter(x=>x>=45);
   if(rs.some(x=>!contains(u,x))||rs.some(x=>!bit(wu,x)))throw Error("lost active row");
   const list=rs.filter(x=>!contains(known,x)),packed=rs.filter(x=>!bit(held,x));
   if(JSON.stringify(list)!==JSON.stringify(packed))throw Error("visible results differ");
   return list;
 }
 function go(node,u,known,wu,held,need){
   stats.nodes++;if(encoded(u)!==wu||encoded(known)!==held)throw Error("state changed");
   if(need===0)return;
   if(node[0]===0)throw Error("missing certificate");
   if(node[0]===3){if(visible(node.slice(1),u,known,wu,held).length)throw Error("not empty");return}
   if(node[0]===1){if(node[1].length<need)throw Error("too few rows");let free=u,m=wu;
     for(const ap of node[1]){
       const row=visible(ap,u,known,wu,held);
       if(row.some(x=>!contains(free,x))||row.some(x=>!bit(m,x)))throw Error("overlap");
       free=free.filter(x=>!contains(row,x));m^=m&encoded(row);
       if(encoded(free)!==m)throw Error("row deletion differs");stats.matching_rows++;
     }return;
   }
   if(node[0]!==2)throw Error("unknown certificate");
   const row=visible(node.slice(1,3),u,known,wu,held),kids=node[3];
   if(row.length!==kids.length)throw Error("branch count");
   let locked=known,h=held;
   for(let i=0;i<row.length;i++){const x=row[i];go(kids[i],u.filter(y=>y!==x),locked,wu^(wu&powers[x]),h,need-1);locked=[x,...locked];h|=powers[x];}
 }
 go(tree,sites,[],initial,0n,Math.max(0,sites.length-17));
}
const fs=require("node:fs");
const cat=readPhysicalCatalogue(fs.readFileSync(process.argv[2],"utf8")), db=buildRowIndex(cat.keys);
const scan={nodes:0,rows:0,matching_rows:0,list_memberships:0,list_compares:0,bit_test:0}, geometry={nodes:0,factors:0,markSites:0};
for(const entry of cat.banks.flat()) {
  comparePhysicalVerifiers(entry,expandIndexed(entry,decodePhysicalEntry(entry,cat.books),db,geometry),scan);
}
if(scan.nodes!==102024||scan.rows!==360963||scan.matching_rows!==313753)throw Error("Physical transcript changed");
console.log(JSON.stringify(scan));
