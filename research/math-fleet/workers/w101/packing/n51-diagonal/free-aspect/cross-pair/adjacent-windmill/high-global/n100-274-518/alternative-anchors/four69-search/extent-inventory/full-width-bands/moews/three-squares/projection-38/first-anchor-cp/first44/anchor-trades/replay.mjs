import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import {execFileSync} from "node:child_process";
import {inflateRawSync} from "node:zlib";
import {fileURLToPath} from "node:url";
import {rectangularRooms, roomTrades, fillReleased} from "./room-trades.mjs";
import {decodeRules} from "../../../../../../rule-corpus/codec.mjs";

const dir=path.dirname(fileURLToPath(import.meta.url));
const repo=execFileSync("git",["rev-parse","--show-toplevel"],{cwd:dir,encoding:"utf8"}).trim();
const data=p=>JSON.parse(fs.readFileSync(p,"utf8"));
const receipt=data(path.join(dir,"search-results.json"));
const seed=data(path.join(dir,"../first-99-missing-44.json"));
const n51=path.join(repo,"research/math-fleet/workers/w101/packing/n51-diagonal/");
const keyMask=ks=>ks.reduce((m,k)=>m|(1n<<BigInt(k-1)),0n);
const all=Array.from({length:100},(_,k)=>k+1);
const keys=m=>all.filter(k=>m&(1n<<BigInt(k-1)));
const first=seed.boards[0].map(t=>t[0]),second=seed.boards[1].map(t=>t[0]);
const roots=[...first,...second].sort((a,b)=>a-b),third=[...seed.boards[2].map(t=>t[0]),44];
const rooms=seed.boards.slice(0,2).map(rectangularRooms);
assert.deepEqual(rooms.map(r=>r.length),receipt.anchorRooms);

const direct=[];
for(let b=0;b<2;b++)for(const [i,room] of rooms[b].entries()){
  if(room.keys.length===31)continue;
  const z=roomTrades(room.w,room.h,[...third,...room.keys],7);
  assert(z.layouts.every(([m])=>m===keyMask(room.keys).toString(16)));
  direct.push([b,i,z.enumerated,z.subsets,z.nodes,z.layouts.length]);
}
assert.deepEqual(direct,receipt.roomSearch.stats);

const ruleRoot=path.join(repo,"research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/four69-search/extent-inventory/full-width-bands/rule-corpus/");
const descriptions=data(path.join(ruleRoot,"index.json")).parts;
const rows=descriptions.filter(p=>p.first[0]<=100).flatMap(p=>decodeRules(fs.readFileSync(path.join(ruleRoot,p.name),"utf8"))).filter(([k])=>k<=100);
assert.equal(rows.length,receipt.ruleClosure.eligible);
const recipes=Array.from({length:101},()=>[]);
for(const [k,s] of rows){
  const m=BigInt("0x"+s),children=keys(m);
  assert.equal(keyMask(children),m);
  assert(children.every(j=>j<k));
  assert.equal(children.reduce((n,j)=>n+j*(j+1),0),k*(k+1));
  recipes[k].push(children);
}
let forced=new Set(),rounds=[];
for(;;){
  const ok=Array(101).fill(false);
  for(let k=1;k<=100;k++)ok[k]=!forced.has(k)||recipes[k].some(children=>children.every(j=>ok[j]));
  const add=roots.filter(k=>!forced.has(k)&&!recipes[k].some(children=>children.every(j=>ok[j])));
  if(!add.length)break;
  for(const k of add)forced.add(k);
  rounds.push(add);
}
assert.deepEqual(rounds,receipt.ruleClosure.forcedOriginalLabels);
assert.equal(forced.size,62);

const full=(1n<<100n)-1n,original=[keyMask(first),keyMask(second)],look=new Map();
for(let b=0;b<2;b++)for(const [i,R]of rooms[b].entries()){
  const dim=[Math.min(R.w,R.h),Math.max(R.w,R.h)].join(","),old=keyMask(R.keys);
  if(!look.has(dim))look.set(dim,[]);
  look.get(dim).push({b,i,old,can:full^(original[b]^old)});
}
const source=data(path.join(n51,receipt.archive.index));
const alternatives=rooms.map(A=>A.map(()=>new Map())),stats=[];
for(const [p,[file,blob]]of source.sourceDonors.entries()){
  const abs=path.join(n51,file);
  assert.equal(execFileSync("git",["hash-object",abs],{encoding:"utf8"}).trim(),blob);
  const lines=inflateRawSync(Buffer.from(fs.readFileSync(abs,"utf8"),"base64")).toString("ascii").trim().split("\n");
  let same=0,matches=0;
  for(const [index,line]of lines.entries()){
    const [w,h,s]=line.split(" ");
    const list=look.get([Math.min(+w,+h),Math.max(+w,+h)].join(","));
    if(!list)continue;
    same++;
    const m=BigInt("0x"+s);
    for(const q of list)if(m!==q.old && (m&q.can)===m){
      matches++;
      const use=alternatives[q.b][q.i];
      if(!use.has(s))use.set(s,[p,index]);
    }
  }
  stats.push([lines.length,same,matches]);
}
assert.deepEqual(stats,receipt.archive.sourceRows);
const emitted=alternatives.map(A=>A.flatMap((m,room)=>[...m].map(([mask,ref])=>({room,mask,ref}))));
assert.deepEqual(emitted,receipt.archive.oneBoardRetilings);
for(const item of emitted[0]){
  const old=rooms[0][item.room].keys,newKeys=keys(BigInt("0x"+item.mask));
  const fixedA=[...first.filter(k=>!old.includes(k)),...newKeys];
  const mandatory=newKeys.filter(k=>second.includes(k)),rest=second.filter(k=>!mandatory.includes(k));
  const trials=[[],...rest.map(k=>[k]),...rest.flatMap((k,i)=>rest.slice(i+1).map(l=>[k,l]))];
  for(const extra of trials){
    const remove=[...mandatory,...extra],fixedB=second.filter(k=>!remove.includes(k));
    const allowed=all.filter(k=>!fixedA.includes(k)&&!fixedB.includes(k));
    const result=fillReleased(seed.boards[1],remove,allowed,300000,1);
    assert(!result.capped);
    assert.equal(result.answers.length,0);
  }
}
console.log(JSON.stringify({rooms:rooms.map(r=>r.length), direct:receipt.roomSearch.exactAreaSubsets,
  sourceRows:receipt.archive.totalSourceRows, alternatives:emitted.map(a=>a.length), forced:forced.size}));
