"use strict";
const fs=require("node:fs");
const path=require("node:path");
const zlib=require("node:zlib");
const crypto=require("node:crypto");
const {verifyShard}=require("./verify-prefix-shard");

function verifyPiece(n,first,second=0) {
  const dir=path.join(__dirname,"order"+n), index=JSON.parse(fs.readFileSync(path.join(dir,"receipt.json")));
  const raw=zlib.gunzipSync(fs.readFileSync(path.join(dir,"first-"+first+".json.gz")));
  const digest=crypto.createHash("sha256").update(raw).digest("hex");
  if(digest!==index.packetSHA256[first-1])throw Error("archived packet digest");
  const packet=JSON.parse(raw);
  if(packet.first!==first||packet.n!==n||packet.open.length!==0||packet.fixedPrefix)throw Error("unexpected packet root");
  if(second){
    if(second===first||second<1||second>=n||!Number.isInteger(second))throw Error("second distance");
    if(packet.cuts.some(c=>c.prefix.length<2||c.prefix[0]!==first||!Number.isInteger(c.prefix[1])||c.prefix[1]===first||c.prefix[1]<1||c.prefix[1]>=n))throw Error("cannot partition at the second distance");
    const selected=packet.cuts.filter(c=>c.prefix[1]===second);
    const used=[...new Set(selected.filter(c=>c.index!==undefined).map(c=>c.index))];
    const pos=new Map(used.map((v,i)=>[v,i]));
    const piece={n,first,fixedPrefix:[first,second],groups:packet.groups,profiles:used.map(j=>packet.profiles[j]),cuts:selected.map(c=>c.index===undefined?c:{...c,index:pos.get(c.index)}),open:[]};
    return {receipt:verifyShard(piece),digest,used};
  }
  return {receipt:verifyShard(packet),digest,used:packet.profiles.map((_,i)=>i)};
}
function combine(n,pieces){
  const ix=JSON.parse(fs.readFileSync(path.join(__dirname,"order"+n,"receipt.json")));
  let strict=0n,identity=0n;
  for(let d=1;d<n;d++){
    const part=pieces.filter(x=>x.receipt.first===d);
    const sec=part.map(x=>x.receipt.fixedPrefix?.[1]||0).sort((a,b)=>a-b);
    const expect=sec.length===1?[0]:Array.from({length:n-1},(_,i)=>i+1).filter(x=>x!==d);
    if(JSON.stringify(sec)!==JSON.stringify(expect))throw Error("missing or duplicate sector "+d);
    const r=ix.shards[d-1];const used=new Set();
    let leaves=0,lt=0n,eq=0n,min=null;
    for(const x of part){
      const t=x.receipt;
      if(t.n!==n||t.open!=="0"||x.digest!==ix.packetSHA256[d-1]||(t.fixedPrefix&&t.fixedPrefix[0]!==d))throw Error("invalid piece");
      leaves+=t.leaves;lt+=BigInt(t.strict);eq+=BigInt(t.identity);
      x.used.forEach(v=>used.add(v));
      if(t.leastBlockLogLowerTrillionths!==null){const v=BigInt(t.leastBlockLogLowerTrillionths);if(min===null||v<min)min=v;}
    }
    if(r.first!==d||r.n!==n||r.open!=="0"||r.leaves!==leaves||r.strict!==String(lt)||r.identity!==String(eq)||r.references!==used.size||r.leastBlockLogLowerTrillionths!==(min===null?null:String(min)))throw Error("shard summary "+d);
    strict+=lt;identity+=eq;
  }
  let total=1n;for(let i=2;i<n;i++)total*=BigInt(i);
  if(pieces.some(x=>x.receipt.first<1||x.receipt.first>=n)||ix.shards.length!==n-1||identity!==1n||strict+identity!==total||ix.checked!==String(total)||ix.strict!==String(strict)||ix.identity!=="1")throw Error("order coverage");
  return {n,checked:String(total),strict:String(strict),identity:"1",independentlyReplayedPieces:pieces.length,originalRootVerdict:null};
}
module.exports={verifyPiece,combine};
if(require.main===module){const [n,first,second]=process.argv.slice(2).map(Number);console.log(JSON.stringify(verifyPiece(n,first,second)));}
