"use strict";
/* Check W114's 4,958 original cut subtrees in the order required by the
   Lean inductive constructors. Each historical row uses sorted factors.
   The canonical generator preserves its own order, so both the cost vector
   and all child proof indices must follow the corresponding permutation. */
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const zlib = require("node:zlib");
const {arithmetic} = require("../direct/verify_847.cjs");
function replayZeroRoot(record, reader, arithmetic, onRow=()=>{}) {
  const positionEqual=(a,b)=>["bit","byte","index","next"].every(k=>a[k]===b[k]);
  Object.assign(reader,record.begin);
  const nativeKey=(b,d,xs)=>[b,d,...xs.map(String).sort()].join("/");
  let nodes=0,leaves=0,priced=0;
  function walk(state,parentCut,native){
    const local=nodes++;
    const w=reader.step(state,parentCut);
    const b=BigInt(state.b),D=BigInt(state.D);
    const xs=native.map(BigInt);
    const isLeaf=6n*xs.reduce((s,x)=>s*x,1n)<=D;
    if(isLeaf!==!!w.terminal||state.c!==0||state.level<=0)throw Error("invalid terminal or state "+local);
    if(isLeaf){leaves++;onRow({local,state,xs:native,witness:null,children:[]});return local}
    const byFactor=new Map(state.X.map((f,i)=>[String(f),BigInt(w.costs[i])]));
    const prices=xs.map(x=>byFactor.get(String(x)));
    if(prices.some(n=>n===undefined))throw Error("factor mismatch "+local);
    const z=BigInt(w.z);
    const failure=arithmetic.price(b,D,xs,z,BigInt(w.H),BigInt(w.scale),prices);
    if(failure)throw Error("price "+local+" "+failure+" in "+JSON.stringify(state));
    const children=arithmetic.successor(b,D,xs,z);
    if(children.length!==w.children.length)throw Error("wrong degree "+local);
    const byChild=new Map(children.map((t,i)=>[nativeKey(...t),i]));
    const positions=Array(children.length);
    for(const child of w.children){
      const j=byChild.get(nativeKey(child.b,child.D,child.X));
      if(j===undefined||positions[j]!==undefined||child.level!==state.level-1)throw Error("unmatched successor "+local);
      positions[j]=walk(child,w.z,children[j][2].map(String));
    }
    if(positions.includes(undefined))throw Error("missing successor "+local);
    priced++;
    onRow({local,state,xs:native,witness:{z:w.z,H:w.H,M:w.scale,a:prices.map(String)},children:positions});
    return local;
  }
  walk(record.state,record.parentZ,record.state.X.map(String));
  if(nodes!==record.rows||!positionEqual(reader.position(),record.end))throw Error("incomplete original subtree "+record.preorder);
  return {nodes,priced,terminal:leaves};
}
function checked(file, expected) {
  const data=fs.readFileSync(file);
  const hash=crypto.createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  if(hash!==expected) throw Error("unexpected input at "+file);
  return data;
}
function loadEvidence(repository){
  const base=path.resolve(repository,"research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate");
  const dir=path.join(base,"numerical"), ref=path.join(dir,"hosted-evidence/47-boundaries/zero-roots.jsonl.gz");
  const rows=zlib.gunzipSync(checked(ref,"350c28f5c300e217bc5a2e1af6e0a35f9ad192ca")).toString().trim().split("\n").map(s=>JSON.parse(s));
  const policy=JSON.parse(checked(path.join(dir,"47-policy.json"),"9c250b5134eac4519d92b26c869b4afc2397b604"));
  const source=checked(path.join(base,"development/ZeroThree.lean"),"82d732ecd5aeb21662f95f356ddbd4768f6779de").toString();
  const {Reader}=require(path.join(dir,"47-replay.cjs"));
  return {rows, reader:new Reader(policy), checker:arithmetic(source)};
}
module.exports={replayZeroRoot,loadEvidence};
if(require.main===module){
  if(process.argv.length!==3)throw Error("usage: node replay_frontier.cjs <math-work checkout>");
  const {rows,reader,checker}=loadEvidence(process.argv[2]);
  const counts={roots:0,nodes:0,terminal:0,priced:0};
  for(const row of rows){
    const result=replayZeroRoot(row,reader,checker);
    for(const key of Object.keys(result))counts[key]+=result[key];
    counts.roots++;
  }
  if(counts.roots!==4958||counts.nodes!==365544||counts.priced!==275101||counts.terminal!==90443)throw Error("wrong totals");
  console.log(JSON.stringify({counts,arithmetic:checker.metrics},null,2));
}
