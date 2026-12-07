"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");

function inspectGreenDonors(rows){
 function insist(v,s){if(!v)throw new Error(s);}
 const end=217,marks=new Map([[97,false],[103,false],[108,true],[109,false],[110,true],[217,false]]);
 const reflect=x=>end-x,orbit=x=>[x,reflect(x)],ap=(a,b,c)=>{const q=[a,b,c].sort((u,v)=>u-v);return q[0]<q[1]&&q[1]-q[0]===q[2]-q[1];};
 const deg=Array(218).fill(0);let triples=0,blue=0;
 for(let d=1;2*d<=end;d++)for(let a=0;a+2*d<=end;a++){for(let i=0;i<3;i++)deg[a+i*d]++;triples++;}
 for(let d=1;14*d<=end;d++)blue+=218-14*d;
 insist(triples===11772&&blue===1590&&deg.every((a,i)=>a===108+Math.min(i,end-i)),"Actual AP incidence degrees");
 const initial=[];for(const a of orbit(1))for(const b of orbit(2))if(ap(0,a,b))initial.push([a,b]);
 insist(JSON.stringify(initial)==="[[1,2]]","Endpoint stabilizer seed");
 for(let j=2;j<end;j++){
  const possible=Array.from({length:218},(_,i)=>i).filter(i=>i>j&&ap(j-1,j,i));insist(possible.length===1&&possible[0]===j+1,"Inductive forced site "+j);
 }
 function splitPremises(s){
  let buf="",depth=0;const arr=[];for(const c of s.slice(s.indexOf(",")+1)){if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c==="→"&&depth===0){arr.push(buf.trim().replace(/\s+/g," "));buf="";}else buf+=c;}arr.push(buf.trim().replace(/\s+/g," "));return arr;
 }
 function units(s){
  const assumed=[];const unit=(t)=>{let m=/^[cr] (\d+) = (true|false)$/.exec(t)||/^[cr] \(Fin\.ofNat 217 (\d+)\) = (true|false)$/.exec(t);return m&&[Number(m[1]),m[2]==="true"];};
  for(const p of splitPremises(s)){if(p.startsWith("∃"))break;const x=unit(p);if(x){assumed.push(x);continue;}
   let m=/^\(∀ i : Fin 217, (\d+) < i\.val → i\.val < (\d+) → r i = false\)$/.exec(p)||/^\(∀ i : Nat, (\d+) < i → i < (\d+) → c i = false\)$/.exec(p);
   if(m){for(let j=+m[1]+1;j<+m[2];j++)assumed.push([j,false]);continue;}
   if(p.startsWith("(")&&p.endsWith(")")&&p.includes(" ∧ ")){const xs=p.slice(1,-1).split(" ∧ ").map(unit);if(xs.every(Boolean))assumed.push(...xs);}
  }
  if(s.includes("∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,")&&s.includes("(217 - (2 - t.val) * d.val)) = true"))assumed.push([217,true]);
  if(s.includes("∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,")&&s.includes("(217 - (14 - t.val) * d.val)) = false"))assumed.push([217,false]);
  return assumed;
 }
 const out=[],other=[];
 for(const q of rows){if(!/^∀ (r : Fin 217|c : Nat) → Bool,/.test(q.body)){other.push(q.proof);continue;}
  const need=units(q.body),w=[];for(const f of [x=>x,reflect]){const z=need.find(([i,b])=>marks.has(f(i))&&marks.get(f(i))!==b);insist(z,"An actual uncovered compatible donor: "+q.proof);w.push({donor_cell:z[0],donor_red:z[1],p110_cell:f(z[0]),p110_red:marks.get(f(z[0]))});}
  out.push({proof:q.proof,indexed_proof:q.indexed_proof,parent:q.parent_git,hypothesis:q.h,identity:w[0],reflection:w[1]});
 }
 return{n:218,red_triples:triples,blue_progressions:blue,vertex_degree_classes:new Set(deg).size,automorphisms:2,normalized_images_of_1_and_2:initial,forced_subsequent_sites:215,parents:new Set(rows.map(q=>q.parent_git)).size,ordinary:out,other_shapes:other};
}

const input = fs.readFileSync(path.join(__dirname, "registered-inputs.json"));
const digest = crypto.createHash("sha256").update(input).digest("hex");
if (digest !== "981d509928e2b1b52d0798f15672bbfa5f2d36db4e6a02f8a78e4accf43fd627") throw Error("Original source data digest changed");
const rows = JSON.parse(input);
if (process.argv.length > 2) {
  if (process.argv.length !== 4 || process.argv[2] !== "--upstream") {
    throw Error("Usage: node verify.cjs [--upstream <upstream Git checkout>]");
  }
  const { execFileSync } = require("node:child_process");
  const pin = "a9c0bd3479978248408e29ca285b6660e625b0ee";
  const bodies = new Map();
  for (const row of rows) {
    const qualified = pin + ":" + row.prerequisite;
    if (!bodies.has(qualified)) {
      const read = (...args) => execFileSync("git", ["-C", process.argv[3], ...args], {encoding: "utf8", maxBuffer: 10000000});
      if (read("rev-parse", qualified).trim() !== row.parent_git) throw Error("Wrong original prerequisite " + row.prerequisite);
      bodies.set(qualified, read("cat-file", "blob", row.parent_git));
    }
    if (!bodies.get(qualified).includes(row.body)) throw Error("Original hypothesis text changed: " + row.proof);
  }
}
const r = inspectGreenDonors(rows);
const observed = JSON.stringify(r, null, 2) + "\n";
if (observed !== fs.readFileSync(path.join(__dirname, "result.json"), "utf8")) throw Error("Witness readback mismatch");
process.stdout.write(JSON.stringify({input_sha256:digest,red_triples:r.red_triples,blue_progressions:r.blue_progressions,automorphisms:r.automorphisms,ordinary_donors:r.ordinary.length,other_shapes:r.other_shapes.length}) + "\n");
