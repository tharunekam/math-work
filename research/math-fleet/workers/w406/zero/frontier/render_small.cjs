"use strict";
/* Generate original Valid derivations for every cut tree below a row limit.
   Explicit terms use canonical predecessor lists; W114's sorted inventory is
   needed only when reading the original compressed policy, never as an axiom. */
const fs = require("node:fs");
const path = require("node:path");
const {loadEvidence,replayZeroRoot} = require("./replay_frontier.cjs");
const NS = "MathFleet.W406.Forest47";
const groupName = n => String(n).padStart(3,"0");
const zeroName = n => String(n).padStart(4,"0");
const list = xs => "[" + xs.join(",") + "]";
const valid = (s,xs) => "ZeroThree.Valid " + [s.level,s.b,s.D,list(xs)].join(" ");
function proof(index, row) {
  const s = row.state, xs = row.xs, base = [s.b,s.D,list(xs)].join(" ");
  const name = "small" + zeroName(index) + "_" + row.local;
  const type = valid(s,xs);
  if (!row.witness) return "theorem " + name + " : " + type + " := .base (by decide)\n";
  const p = row.witness, terms = [base,p.z,p.H,p.M,list(p.a)].join(" ");
  const children = row.children;
  const childType = "(Nat × Nat × List Nat)";
  const childTerms = children.map(n => {
    const t=row.lookup.get(n);
    return "(" + [t.state.b,t.state.D,list(t.xs)].join(",") + ")";
  });
  const lines = [
    "private theorem " + name + "_price : ZeroThree.nodeTest " + terms + " = true := by decide +kernel",
    "private theorem " + name + "_children : ZeroThree.successorList " + base + " " + p.z + " =",
    "    (" + list(childTerms) + " : List " + childType + ") := by decide +kernel",
    "theorem " + name + " : " + type + " := by",
    "  apply ZeroThree.Valid.step " + name + "_price",
    "  intro s hs",
    "  change s ∈ ZeroThree.successorList " + base + " " + p.z + " at hs",
    "  rw [" + name + "_children] at hs"];
  let h = "hs", indent = "  ";
  for (let i=0; i<children.length; i++) {
    lines.push(indent+"cases "+h+" with",indent+"| head => exact small"+zeroName(index)+"_"+children[i]);
    h = "h"+(i+1);
    lines.push(indent+"| tail _ "+h+" =>");
    indent += "  ";
  }
  lines.push(indent+"cases "+h,"");
  return lines.join("\n");
}
function generate(repository, output, limit) {
  if (!Number.isSafeInteger(limit)||limit<1) throw Error("invalid positive row limit");
  const {rows,reader,checker}=loadEvidence(repository);
  const directory=path.resolve(output,"MathFleet/W406/Forest47");
  fs.mkdirSync(directory,{recursive:true});
  const save=(name,lines)=>fs.writeFileSync(path.join(directory,name+".lean"),lines.join("\n")+"\n");
  const counts={root_limit:limit,remaining:0,discharged:0,proved_rows:0,terminal:0,priced:0,parts:0};
  const groups=[];
  for(let start=0;start<rows.length;start+=32){
    const g=groupName(start/32), group=rows.slice(start,start+32);
    const members=[], fields=[];
    let terms=[], size=0, part=0, previous="Cuts";
    function flush(){
      if(!terms.length)return;
      const name="Small"+g+"Part"+groupName(part++);
      save(name,["import "+NS+"."+previous,"namespace "+NS,"open MathFleet.W114",
        "set_option maxRecDepth 131072","set_option maxHeartbeats 100000000",...terms,"end "+NS]);
      previous=name;terms=[];size=0;counts.parts++;
    }
    group.forEach((r,j)=>{
      const index=start+j, field="z"+zeroName(index), xs=r.state.X;
      if(r.rows>limit){
        counts.remaining++;
        members.push("  "+field+" : "+valid(r.state,xs));
        fields.push("  "+field+" := h."+field);
        return;
      }
      const lookup=new Map();
      const checked=replayZeroRoot(r,reader,checker,row=>{
        row.lookup=lookup;
        if(size>=16)flush();
        terms.push(proof(index,row));
        lookup.set(row.local,{state:row.state,xs:row.xs});
        size++;
      });
      counts.discharged++;counts.proved_rows+=checked.nodes;counts.terminal+=checked.terminal;counts.priced+=checked.priced;
      fields.push("  "+field+" := small"+zeroName(index)+"_0");
    });
    flush();
    const needs=members.length>0, name="SmallGroup"+g;
    groups.push({id:g,needs,name});
    const declaration=needs?["structure Large"+g+" : Prop where",...members,""]:[];
    save(name,["import "+NS+"."+previous,"namespace "+NS,"open MathFleet.W114",...declaration,
      "theorem supplySmall"+g+(needs?" (h : Large"+g+")":"")+" : CutGroup"+g+" where",
      ...fields,"#print axioms supplySmall"+g,"end "+NS]);
  }
  const open=groups.filter(g=>g.needs);
  save("SmallFrontier",[
    ...groups.map(g=>"import "+NS+"."+g.name),"namespace "+NS,
    ...(open.length ? ["structure LargerCuts : Prop where",...open.map(g=>"  g"+g.id+" : Large"+g.id),""] : []),
    "theorem supplySmallCuts"+(open.length?" (h : LargerCuts)":"")+" : CutProofs where",
    ...groups.map(g=>"  g"+g.id+" := supplySmall"+g.id+(g.needs?" h.g"+g.id:"")),
    "#print axioms supplySmallCuts","end "+NS]);
  if(counts.remaining+counts.discharged!==4958)throw Error("incorrect root partition");
  return counts;
}
module.exports={generate,proof};
if(require.main===module){
  if(process.argv.length!==5)throw Error("usage: node render_small.cjs <math-work> <output> <maximum-root-size>");
  console.log(JSON.stringify(generate(process.argv[2],process.argv[3],Number(process.argv[4])),null,2));
}
