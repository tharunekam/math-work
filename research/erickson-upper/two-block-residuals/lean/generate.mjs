import { readFileSync, writeFileSync } from "node:fs";

function emitLean(packets, gaps, targets, forbidden) {
  const files={}, weights=[], gap=new Set(gaps), prior=new Set(forbidden);
  const actualTargets=[...new Set(gaps.flatMap(x=>[x+1,x+2]))].sort((a,b)=>a-b);
  if (JSON.stringify(actualTargets)!==JSON.stringify(targets)) throw Error("shifted targets mismatch");
  const hex=x=>"0x"+x.toString(16), bits=xs=>xs.reduce((m,x)=>m|(1n<<BigInt(x)),0n);
  const before=c=>(1n<<BigInt(c))-1n;
  const base=[];
  for (const a of [false,true]) for (const b of [false,true]) {
    base.push(bits(targets.filter(m=>!prior.has(m)&&m!==16&&(!gap.has(m-1)||a)&&(!gap.has(m-2)||b))));
  }
  const defs=`import SevenFiniteCore
import FourSixData

namespace Erickson432
open EricksonFamily.FourSix EricksonSevenFinite
set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The two bits record whether the full internal palettes at shifts one and two are gaps. -/
def baseMask : Bool → Bool → Nat
  | false, false => ${hex(base[0])}
  | false, true => ${hex(base[1])}
  | true, false => ${hex(base[2])}
  | true, true => ${hex(base[3])}

def requiredAt (m : Nat) (one two : Bool) : Bool :=
  !EricksonXorArithmetic.forbidden.contains m && !(decide (m=16)) &&
    (!gaps.contains (m-1) || one) && (!gaps.contains (m-2) || two)

private theorem masks_correct (one two : Bool) :
    targets.all (fun m => decide ((baseMask one two).testBit m = requiredAt m one two)) = true := by
  cases one <;> cases two <;> decide +kernel

theorem mask_bit {m : Nat} (hm : m∈targets) (one two : Bool) :
    (baseMask one two).testBit m = requiredAt m one two :=
  of_decide_eq_true (List.all_eq_true.mp (masks_correct one two) m hm)

/-- Keep exactly those forbidden palette sizes strictly below c. -/
def rowMask (c : Nat) : Nat :=
  baseMask (gaps.contains (c-1)) (gaps.contains (c-2)) % (2^c)

structure WitnessRow where
  c : Nat
  proof : Covered c (rowMask c)

end Erickson432
`;files['Palette432Masks.lean']=defs;
  const byC=new Map(targets.map(c=>[c,[]]));
  for (const [c,v,assigned] of packets) {
    if (!byC.has(c)||assigned.length===0) throw Error("invalid row");
    let tpl;
    if(v.length===7) {const [a,b,aa,at,bb,bt,ab]=v; tpl=[a,b,0,aa,at,bb,bt,0,0,ab,0,0];} else if(v.length===12) tpl=v; else throw Error("mode arity");
    const [a,b,d,...roles]=tpl;
    if (roles.some(x=>x<0||x>2)) throw Error("role");
    byC.get(c).push({mask:bits(assigned),cost:(a+1)*(b+1)*(d+1),term:`(checked (w:=⟨${a},${b},${d},⟨${roles.join(',')}⟩⟩) (mask:=${hex(bits(assigned))}) (by decide +kernel))`});
  }
  const unions=ts=>ts.length===1?ts[0]:`(union ${unions(ts.slice(0,Math.floor(ts.length/2)))} ${unions(ts.slice(Math.floor(ts.length/2)))})`;
  let chunk=[],total=0,ids=[];
  function flush(){if(!chunk.length)return;let name='Palette432Part'+String(ids.length).padStart(2,'0');ids.push(name);files[name+'.lean']=`import SevenFiniteCore

namespace Erickson432
open EricksonSevenFinite
set_option maxRecDepth 65536
set_option maxHeartbeats 0

${chunk.map(x=>x.src).join('\n')}
end Erickson432
`;weights.push([name,chunk.length,total]);chunk=[];total=0;}
  let rowTerms=[];
  for(const [c,w] of byC) {
    const m=base[Number(gap.has(c-1))*2+Number(gap.has(c-2))]&before(c);
    if(w.reduce((v,x)=>v|x.mask,0n)!==m) throw Error("sparse row mismatch "+c);
    if(!w.length) {rowTerms.push(`⟨${c}, empty ${c}⟩`);continue;}
    const cost=w.reduce((s,x)=>s+x.cost,0);
    if(total+cost>16000) flush();
    chunk.push({src:`theorem cover_${c} : Covered ${c} ${hex(m)} :=\n  ${unions(w.map(x=>x.term))}\n`});
    total+=cost;rowTerms.push(`⟨${c}, cover_${c}⟩`);
  }
  flush();
  files['Palette432Rows.lean']=`import Palette432Masks
${ids.map(x=>'import '+x).join('\n')}

namespace Erickson432
open EricksonSevenFinite EricksonFamily.FourSix
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def witnessRows : List WitnessRow := [
  ${rowTerms.join(',\n  ')}]

private theorem row_keys : witnessRows.map WitnessRow.c = targets := by rfl

theorem sparse_cover {c : Nat} (hc : c∈targets) : Covered c (rowMask c) := by
  have member : c ∈ witnessRows.map WitnessRow.c := by
    rw [row_keys]
    exact hc
  obtain ⟨r,_,eq⟩ := List.mem_map.mp member
  exact eq ▸ r.proof

end Erickson432
`;
  return {files,weights};
}

const read = name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));
const data=read("../packet.json");
const targets=[...new Set(data.gaps.flatMap(j=>[j+1,j+2]))].sort((a,b)=>a-b);
const source=emitLean(data.modes.reduced.tables.flatMap(n=>read("../"+n)),data.gaps,targets,data.uniformFourTargets);
for(const [name,text] of Object.entries(source.files))writeFileSync(new URL(name,import.meta.url),text);
console.log("Generated Lean modules",Object.keys(source.files).length);
