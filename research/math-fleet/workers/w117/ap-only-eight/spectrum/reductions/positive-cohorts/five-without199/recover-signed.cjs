"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const vm = require("node:vm");
const [sourceFile,coverFile,priorRoot,pickText,output] = process.argv.slice(2);
const pick = Number(pickText);
if (![219,229].includes(pick)) throw Error("undescribed source choice");
const expected={219:{prefix:"a483ac0a0be372628fb02704b6150676d1a216c8dab298cf6ea060a652cfd9d7",full:"766bea1ff02a9410ececee8d0b470865cd1cfe384b6297f8b5c9cc9b9a047224",words:2986563,n:17},229:{prefix:"4818e48fd079e549190d51aae7bd93bbd46c5a080065f9389c203590dda834ea",full:"5af96514f42687f43073adb300c1bbb9e9321f45267606f3c62a8be8aae8da20",words:1749961,n:23}}[pick];
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const git=b=>crypto.createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
const source=fs.readFileSync(sourceFile);
if(git(source)!=="1052e765ed7179ac3dc9c6f4cb698b480b29f7d5")throw Error("original producer source changed");
const code=source.toString("utf8");
function fn(name){
  const start=code.indexOf("function "+name+"(");
  if(start<0)throw Error("missing original function "+name);
  const open=code.indexOf("{",start);
  let depth=0;
  for(let i=open;i<code.length;i++){
    if(code[i]==="{")depth++;
    if(code[i]==="}"&&--depth===0)return vm.runInThisContext("("+code.slice(start,i+1)+")");
  }
  throw Error("unbalanced source "+name);
}
const {search,audit}={search:fn("originalSearch"),audit:fn("auditOriginalTape")};
const orig=function orig(){const rows=[];for(const [m,s] of [[2,-1],[16,1]])for(let d=1;m*d<278;d++)for(let a=1;a+m*d<=278;a++)rows.push(Array.from({length:m+1},(_,t)=>s*(a+t*d)));for(let d=1;d<=139;d++)rows.push([-(279-2*d),-(279-d)]);rows.push([-278],[-277],Array.from({length:15},(_,j)=>262+j));return rows};const D=orig(),dimacs=Buffer.from("p cnf 278 21602\n"+D.map(q=>q.join(" ")+" 0\n").join(""));
if(sha(dimacs)!=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729")throw Error("original changed");
const spec=JSON.parse(fs.readFileSync(coverFile,"utf8")),g=spec.children[spec.order.indexOf(pick)];
if(g.at(-1)!==pick||spec.source_row!==20313)throw Error("wrong mathematical choice");
fs.mkdirSync(output,{recursive:true});
let prefix;
if(pick===229){
  const r=JSON.parse(fs.readFileSync(path.join(priorRoot,"229","receipt.json"),"utf8"));
  prefix=Buffer.concat(r.parts.map(q=>{
    const b=fs.readFileSync(path.join(priorRoot,"229",path.basename(q.path)));
    if(git(b)!==q.git||sha(b)!==q.sha256)throw Error("earlier signed prefix part");
    return b;
  }));
}else{
  const q=search(g,D,1100000);
  if(!q.bounded||q.model)throw Error("unexpected earlier frontier");
  prefix=Buffer.from(q.raw);
}
if(prefix.length!==2200000||sha(prefix)!==expected.prefix)throw Error("earlier prefix changed");
const a=audit(prefix,g,D,0);
if(a.frontier.length!==expected.n)throw Error("earlier signed frontier changed");
const blocks=[prefix],records=[];
for(const [i,s] of a.frontier.entries()){
  const v=search(g.concat(s),D,1400000),r=Buffer.from(v.raw);
  const verified=audit(r,g.concat(s),D,0);
  if(v.model||v.bounded||verified.frontier.length)throw Error("incomplete signed branch "+i);
  blocks.push(r);records.push({index:i,signed_suffix:s,words:verified.counts.nodes,sha256:sha(r)});
}
const all=Buffer.concat(blocks),v=audit(all,g,D,0);
if(v.frontier.length||v.counts.nodes!==expected.words||sha(all)!==expected.full)throw Error("restored full original mismatch");
fs.writeFileSync(path.join(output,"whole.u16"),all);
const m={pick,signed_guard:g,source_row:20313,original_sha256:sha(dimacs),original_source_git:git(source),prefix_sha256:sha(prefix),prior_words:prefix.length/2,complete:true,continuations:records,whole_sha256:sha(all),whole_words:v.counts.nodes,counts:v.counts,whole_H4:false};
fs.writeFileSync(path.join(output,"complete.json"),JSON.stringify(m,null,2)+"\n");
console.log("GENUINE_SOURCE_CHOICE",JSON.stringify(m));
