import assert from "node:assert/strict";
import {existsSync,readFileSync,writeFileSync,readdirSync,mkdirSync} from "node:fs";
import {resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {gunzipSync} from "node:zlib";
import {execFileSync} from "node:child_process";
import {searchAssignments} from "../siss22/search_slot_assignments.mjs";
import {orientByChains} from "../../orient_sequence_chain.mjs";
import {indexSeedClosure} from "./index_high_prefix_seeds.mjs";
import {prepareRestrictedClosure} from "./prepared_geometric_rules.mjs";
import {smallHighTails} from "./small_high_tails.mjs";
import {anyPrefixPartition} from "./any_high_prefix.mjs";

const repoDir=fileURLToPath(new URL("../../",import.meta.url));
const base=resolve(repoDir,"free-aspect"),out=resolve(process.argv[3]);
const json=p=>JSON.parse(readFileSync(p,"utf8"));
const read=p=>json(resolve(base,p));
const slots=process.argv[2]==="slots",tails=process.argv[2]==="tails";
const raw=process.argv[2]==="prefixes";
if(!slots&&!tails&&!raw)throw Error("Expected slots, tails, or prefixes");
mkdirSync(out,{recursive:true});
function save(name,value){const data=JSON.stringify(value)+"\n";writeFileSync(resolve(out,name),data);console.log(JSON.stringify({output:name,bytes:data.length}));}
function verify(ts,labels,w,h){const used=new Set;
  for(const [i,t] of ts.entries()){
    const [k,x,y,a,b]=t;assert(labels.includes(k)&&!used.has(k));used.add(k);
    assert([k,x,y,a,b].every(Number.isInteger)&&Math.abs(a-b)===1&&a*b===k*(k+1));
    assert(x>=0&&y>=0&&x+a<=w&&y+b<=h);
    assert(!ts.slice(0,i).some(([,xx,yy,ww,hh])=>x<xx+ww&&xx<x+a&&y<yy+hh&&yy<y+b));
  }
  assert.equal(used.size,labels.length);
}
if(slots){
  const xs=Array.from({length:10},(_,i)=>read("siss22/sequence-floorplans-"+5*i+".json")).flatMap(x=>x.rows??x);
  for(let off=0;off<xs.length;off+=5){
    const rows=[];
    for(let j=off;j<Math.min(xs.length,off+5);j++){
      const c=xs[j],seed=1981367+j;
      const r=searchAssignments(c.labels,c.best.bestA,c.best.bestB,c.side,c.best.bestF,orientByChains,{iterations:30000,restarts:5,seed});
      verify(r.near,c.labels,r.width,r.height);
      if(r.witness)verify(r.witness,c.labels,c.side,c.side);
      rows.push({n:c.n,anchor:c.anchor,side:c.side,sourceBox:c.best.bestBox,seed,...r});
    }
    save("assignment-first-"+off+".json",{restarts:5,iterations:30000,rows});
  }
}else{
  const archive=read("physical-macros/verified-archive-recipes.json");
  const added=new Set(readFileSync(resolve(base,"siss/siss21-22-geometric-roots.txt"),"utf8").trim().split(/\s+/));
  for(const k of [23,24,25])for(const name of readdirSync(resolve(base,"siss"+k)).filter(x=>x.startsWith("through52-coordinates-")))
    for(const b of read("siss"+k+"/"+name))added.add(b.mask);
  for(const b of read("siss/shaped-trade-coordinates-0.json"))added.add(b.mask);
  added.add(read("physical-macros/target51/raw-204-positive.json").raw.mask);
  for(const r of read("n98-residual-rectangles/new-donors-all-original-prefixes96.json").cases)added.add(r[1]);
  const zip=resolve(repoDir,"../n51-diagonal-results/47542798706/joined-catalogue.zip");
  const bytes=gunzipSync(execFileSync("unzip",["-p",zip,"combined.delta.gz"],{maxBuffer:32*1024*1024}));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),"56f118abc1cc8f24ca15841701de12d1ef31e2f8cbccacd85d79fe5063a4f6cc");
  function* history(){let m=0n,d=0n,s=0n,count=0;for(const byte of bytes){d|=BigInt(byte&127)<<s;
    if(byte&128){s+=7n;continue;}assert(d>0n);m+=d;yield m;d=s=0n;count++;}assert.equal(count,1047721);assert.equal(s,0n);}
  const index=indexSeedClosure(history(),archive.roots.concat([...added]),archive.rules);
  const closure=prepareRestrictedClosure(archive.rules);
  if(tails){
    const input=readdirSync(resolve(base,"siss")).filter(n=>/^high-added-remainders-\d+\.json$/.test(n)).sort((a,b)=>parseInt(a.split("-").pop())-parseInt(b.split("-").pop()));
    const todo=input.flatMap(n=>read("siss/"+n).rows).filter(v=>!v.missing||(BigInt("0x"+v.missing).toString(2).match(/1/g)||[]).length<=22).sort((a,b)=>a.boards-b.boards);
    for(let off=0;off<todo.length;off+=100){
      const name="high-unknown-22-"+off+".json";
      if(existsSync(resolve(base,"siss",name)))continue;
      const rows=[];
      for(const r of todo.slice(off,off+100)){
        const m=BigInt("0x"+r.target),q=index.filter(m),cl=closure(q.survivors,m,q.eligible);
        const z=smallHighTails(m,cl.positive,22,10000);
        rows.push([r.target,r.from,z.nodes,z.limited,z.found]);
      }
      save(name,{offset:off,total:todo.length,rows});
    }
  }else{
    const processed=new Set;
    for(const name of readdirSync(resolve(base,"siss")).filter(s=>/^high-original-(?:prepared|97-126)-\d+\.json$/.test(s))){
      for(const row of read("siss/"+name).rows)if(row.covers?.every(c=>c[1]==="excluded"))processed.add(row.h);
    }
    const todo=[...added].filter(h=>!processed.has(h)),full=(1n<<126n)-1n;
    for(let off=0;off<todo.length;off+=150){const rows=[];
      for(const mask of todo.slice(off,off+150)){
        const first=BigInt("0x"+mask),q=index.filter(full^first),cl=closure(q.survivors,full^first,q.eligible);
        const minimum=Math.max(98,first.toString(2).length),needed=(1n<<BigInt(minimum))-1n;
        const union=cl.positive.reduce((acc,v)=>acc|v,first),missing=needed&~union;
        const z=missing?{status:"missing",labels:missing.toString(16)}:
          anyPrefixPartition(cl.positive,first,minimum,126,10000000);
        if(z.status==="witness")z.derivations=z.chosen.map(h=>cl.recipe(BigInt("0x"+h)));
        rows.push({mask,eligibleSeeds:q.survivors.length,visited:cl.visited,boards:cl.positive.length,...z});
      }
      save("raw-high-after-recovery-"+off+".json",{offset:off,total:todo.length,addedSeeds:added.size,allSeeds:index.counts,rows});
    }
  }
}
