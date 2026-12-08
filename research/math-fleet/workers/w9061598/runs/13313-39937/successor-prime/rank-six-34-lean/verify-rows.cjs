"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function emit(rows,prefix,suffix){const blocks=[];let data=prefix+"\n";for(let i=0;i<rows.length;i+=64){const n="block"+String(i/64).padStart(3,"0"),part=rows.slice(i,i+64);blocks.push(n);data+="private def "+n+" : List Row := [\n"+part.map(q=>`  ⟨${q.i}, ${q.cutPower}, ${q.upper}, ${q.lower}⟩`).join(",\n")+"\n]\n\nprivate theorem "+n+"_ok : "+n+".all accepted = true := by decide\n\n";}data+="def blocks : List (List Row) := [\n"+blocks.map(x=>"  "+x).join(",\n")+"\n]\n\n";data+="theorem catalogue_indices : (blocks.flatten.map Row.index) = List.range 5720 := by decide\n\n";data+="theorem all_blocks_checked : blocks.all (fun b => b.all accepted) = true := by\n  simp only [blocks, List.all_cons, List.all_nil, Bool.true_and,\n"+blocks.map(x=>"    "+x+"_ok").join(",\n")+"]\n\n";return data+suffix;}
const parent=path.join(__dirname,"../rank-six-34-boundaries");
const rows=fs.readdirSync(parent).filter(x=>/^range-\d+\.json$/.test(x)).sort().flatMap(n=>JSON.parse(fs.readFileSync(path.join(parent,n),"utf8")).forced);
assert.equal(rows.length,5720);assert.deepEqual(rows.map(r=>r.i),Array.from({length:5720},(_,i)=>i));
const base=fs.readFileSync(path.join(__dirname,"DirectedAbundance.lean"),"utf8");
const prefix=base.slice(0,base.indexOf("\nprivate def block000")),suffix=base.slice(base.indexOf("theorem catalogue_bounds"));
assert.equal(emit(rows,prefix,suffix),base);
console.log(rows.length,"input rows exactly match the Lean source");
