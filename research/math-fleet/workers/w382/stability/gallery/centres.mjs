import {readFileSync,writeFileSync} from "node:fs";
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const W=read("../complement-33.json").witness;
const word=xs=>String(xs.reduce((m,i)=>m|(1n<<BigInt(i)),0n));
const coordinates=s=>Array.from({length:90},(_,i)=>i).filter(i=>BigInt(s)&(1n<<BigInt(i)));
const seen=new Set(read("../exchange-component4.json").classes.map(c=>c.center));
for(const q of read("../exchange-radius9.json").equalities)
  seen.add(word([...W.filter(x=>!q.removed.includes(x)),...q.added]));
for(const m of [...seen])seen.add(word(coordinates(m).map(x=>89-x)));
const centres=[...seen].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
if(centres.length!==110)throw Error("unexpected gallery size");
writeFileSync(process.argv[2],JSON.stringify(centres,null,2)+"\n");