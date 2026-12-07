"use strict";
const fs = require("node:fs");
const crypto = require("node:crypto");
const factorProof = require("../typed-segments/factor.cjs");

function isolatePackets(original,scalar,factorProof,git){
 const need=(condition,reason)=>{if(!condition)throw Error(reason)};
 const boundary="\ndef red0 : Nat := ";
 need(original.split(boundary).length===2&&scalar.split(boundary).length===2,"A seed boundary changed");
 const prefix=scalar.slice(0,scalar.indexOf(boundary));
 const cuts=[["lemma succ_testBit_uniq ","def firstPerLane "],["lemma firstPerLane_sub ","def pickMask "],["lemma pickMask_sub_M ","def ClosedState "]];
 const exclude=[],regions=[];
 let common=prefix;
 for(const [begin,finish] of cuts){
  const opening="\n"+begin,closing="\n"+finish;
  need(common.split(opening).length===2&&common.split(closing).length===2,"A source boundary changed: "+begin);
  const a=common.indexOf(opening),b=common.indexOf(closing,a);need(b>a,"Incorrect order");
  const removed=common.slice(a,b);
  need(!/^\s*(?:attribute\b|@\s*\[|open\b|set_option\b|namespace\b|end\b|section\b|notation\b|instance\b|variable\b|local\b|scoped\b)/m.test(removed),"Excluded stretch contains a declaration affecting other declarations");
  const declarations=[...removed.matchAll(/^(?:(?:private|protected)\s+)?(?:def|lemma|theorem|abbrev)\s+([^\s{(:]+)/gm)].map(m=>m[1]);
  need(declarations.length>0,"Empty deleted region");exclude.push(...declarations);
  regions.push({begin,finish,git_blob:git(removed),declarations});common=common.slice(0,a)+common.slice(b);
 }
 const combined=common+original.slice(original.indexOf(boundary));
 const tokens=new Set(combined.match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]);
 need(exclude.every(n=>!tokens.has(n)),"An excluded declaration still has a reference");
 const result=factorProof(combined,1);
 const source=result.source;
 const literal=/\(chunk (\d+) (0x[0-9a-f]+)\)/g;
 const input=[...original.matchAll(literal)].map(m=>[m[1],m[2]]);
 const output=[...source.matchAll(literal)].map(m=>[m[1],m[2]]);
 need(input.length&&input.length===output.length&&input.every(([f,b],i)=>f===output[i][0]&&b===output[i][1]),"The original packet data or ordering changed");
 const theoremPattern=/private theorem segment(\d+)_(\d+) : ClosedState 218 \((0x[0-9a-f]+), (0x[0-9a-f]+)\) :=\n\(chunk (\d+) (0x[0-9a-f]+)\)/g;
 const actual=[...source.matchAll(theoremPattern)];
 need(actual.length===input.length,"Each single packet needs its own typed Lean theorem");
 let i=0;
 for(const seed of result.seeds){
  const rootRed=BigInt(new RegExp("^def red"+seed.seed+" : Nat := (0x[0-9a-f]+)$","m").exec(original)[1]);
  const rootBlue=BigInt(new RegExp("^def blue"+seed.seed+" : Nat := (0x[0-9a-f]+)$","m").exec(original)[1]);
  for(const q of seed.positions){
   let red=rootRed,blue=rootBlue;
   for(const [position,isRed] of q.branch_path){
    need(Number.isSafeInteger(position)&&position>=0&&position<218&&typeof isRed==="boolean","Malformed branch");
    if(isRed)red|=1n<<BigInt(position);else blue|=1n<<BigInt(position);
   }
   const m=actual[i];
   need(q.leaves===1&&Number(m[1])===seed.seed&&q.name==="segment"+m[1]+"_"+m[2],"Reordered typed certificate");
   need(red===BigInt(m[3])&&blue===BigInt(m[4])&&m[5]===input[i][0]&&m[6]===input[i][1],"Wrong concrete state or certificate");i++;
  }
 }
 need(source.slice(source.lastIndexOf("\nend OMA.W315FirstRed"))===original.slice(original.lastIndexOf("\nend OMA.W315FirstRed")),"Registered goal changed");
 return {source,removed:regions,seeds:result.seeds.map(x=>({seed:x.seed,packets:x.packets})),packet_count:actual.length};
}

function git(text) {
 const data=Buffer.from(text,"utf8");
 return crypto.createHash("sha1").update(`blob ${data.length}\0`).update(data).digest("hex");
}
if (require.main === module) {
 const [originalFile, scalarFile, outputFile] = process.argv.slice(2);
 if (!originalFile || !scalarFile || !outputFile) throw Error("Expected original, scalar, and output paths");
 const result=isolatePackets(fs.readFileSync(originalFile,"utf8"),fs.readFileSync(scalarFile,"utf8"),factorProof,git);
 if (Buffer.byteLength(result.source,"utf8") > 524288) throw Error("Submission size exceeded");
 fs.writeFileSync(outputFile,result.source);
 console.log(JSON.stringify({git_blob:git(result.source),packets:result.packet_count,seeds:result.seeds}));
}
module.exports=isolatePackets;
