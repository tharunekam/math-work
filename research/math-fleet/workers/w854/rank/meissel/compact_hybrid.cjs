"use strict";

function packHybrid(source, wide) {
  const strip = s => s.split("\n").filter(line=>!line.startsWith("import ")&&!line.startsWith("#print axioms")).join("\n").trim();
  const prior = wide.slice(0,wide.indexOf("def r0 : List (ℕ × ℕ)"));
  const header = prior.split("\n").filter(line=>line.startsWith("import "));
  const sections=[];
  function add(name,contents) {
    let result=strip(contents);
    const unscoped="set_option maxRecDepth 100000\nset_option maxHeartbeats 6000000";
    if(result.includes(unscoped)) {
      if(result.split(unscoped).length!==2)throw Error("Unexpected repeated limit header");
      result=result.replace(unscoped,"");
      const limits="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n";
      result=result.replace(/^(?=(?:private theorem (?:e\d+|chunk\d+)|theorem (?:eprefix\d+|checked)) :)/gm,limits);
    }
    sections.push({name,contents:result});
  }
  add("sieve", strip(prior)+"\n\nend ForwardRanks854.Table");
  for(const name of ["SmallWheel","W854ShortPeriod","W854MeisselBridge","IndexedPairs"]) add(name,source[name]);
  // Normalize declaration-scoped limits before regrouping the indexed proofs.
  function normalizeIndexedLimits(contents) {
    const scoped = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n";
    const groupHeader = "set_option maxRecDepth 100000\nset_option maxHeartbeats 6000000\n";
    const start = contents.indexOf(scoped);
    if (start < 0) return contents;
    return contents.slice(0, start) + groupHeader +
      contents.slice(start + scoped.length).replaceAll(scoped, "");
  }
  let table=normalizeIndexedLimits(source.IndexedTable);
  const definitions=table.match(/^def b\d+ : List \(ℕ × ℕ\) := \[[^\n]*\]$/gm);
  if(definitions?.length!==23) throw Error("Expected 23 indexed lists");
  const encoder=`private def rankedFrom : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | index, p :: rest => (p,index) :: rankedFrom (index+1) rest

`;
  for(const [i,line] of definitions.entries()) {
    const pairs=[...line.matchAll(/\((\d+),(\d+)\)/g)].map(m=>[+m[1],+m[2]]);
    if(!pairs.length||pairs.some((v,j)=>v[1]!==pairs[0][1]+j)) throw Error("Nonconsecutive prime ranks");
    const shorter=`def b${i} : List (ℕ × ℕ) := rankedFrom ${pairs[0][1]} [${pairs.map(r=>r[0]).join(",")}]`;
    table=table.replace(line,(i===0?encoder:"")+shorter);
  }
  add("IndexedTable",table);
  add("block addition",`namespace W854.IndexedPairs

theorem combine {table : ℕ → ℕ} {x y z : ℕ} {l r : List (ℕ × ℕ)} {u v : ℕ}
    (left : currentSum table x y z l = u) (right : currentSum table x y z r = v) :
    currentSum table x y z (l++r) = u+v := sum_join table x y z left right

end W854.IndexedPairs`);
  for(let i=0;i<8;i++) {
    const orig=normalizeIndexedLimits(source["IndexedGroup"+i]),namespace="W854.IndexedGroup"+i;
    let next=orig.slice(0,orig.indexOf("private theorem v"));
    const exported=[...orig.matchAll(/^theorem v(\d+) : semiprimePart table test (\d+) (\d+) 0 \((\d+)\+1\) = (\d+) :=\n  to_semiprime table test \d+ \d+ \d+ (\d+) \d+ \(by decide\) (eprefix\d+)/gm)];
    if(exported.length!==8)throw Error("Expected eight anchor groups");
    for (const row of exported) {
      const [,x,again,y,z,total,length,prefix]=row;
      if(x!==again)throw Error("Anchor mismatch");
      const literals=[...orig.matchAll(new RegExp("^private theorem v"+x+"_(\\d+) : currentSum table "+x+" "+y+" "+z+" b(\\d+) = (\\d+) := by decide \\+kernel$","gm"))];
      if(literals.length!==Number(prefix.slice(7)))throw Error("Missing block");
      next+=`namespace Anchor${x}\nprivate abbrev value := currentSum table ${x} ${y} ${z}\n`;
      let proof="", introduce="";
      for(let i=0;i<literals.length;i+=8) {
        const group=literals.slice(i,i+8);
        const obligations=[],names=[];
        for(const [,idx,block,n] of group) {
          if(idx!==block)throw Error("Block index mismatch");
          obligations.push(`value b${idx} = ${n}`);
          names.push("c"+idx);
          proof=proof?`combine (${proof}) c${idx}`:"c"+idx;
        }
        const chunk="chunk"+(i/8);
        const goals=names.map(()=>"?_").join(", ");
        const verify=group.length===1?"by decide +kernel":`by\n  refine ⟨${goals}⟩ <;> decide +kernel`;
        next+=`private theorem ${chunk} : ${obligations.join(" ∧ ")} := ${verify}\n`;
        introduce+=group.length===1?`  have ${names[0]} := ${chunk}\n`:`  rcases ${chunk} with ⟨${names.join(", ")}⟩\n`;
      }
      next+=`\ntheorem checked : semiprimePart table test ${x} ${y} 0 (${z}+1) = ${total} := by\n${introduce}  exact to_semiprime table test ${x} ${y} ${z} ${length} ${total} (by decide) ${prefix}\n    (${proof})\nend Anchor${x}\n\n`;
      next+=`theorem v${x} : semiprimePart table test ${x} ${y} 0 (${z}+1) = ${total} := Anchor${x}.checked\n\n`;
    }
    add("IndexedGroup"+i,next+"end "+namespace);
  }
  const h=source.HybridRanks;
  const cutoff=h.indexOf("set_option maxRecDepth 250000 in\ntheorem q16_1 ");
  if(cutoff<0)throw Error("Missing first hybrid query");
  const conversion=`theorem fromMask {n A : ℕ} {rows : List (ℕ × ℕ)} (known : Good A rows) (o c : ℕ)
    (member : (o,c) ∈ rows := by decide)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = A+o := by decide) :
    c+2700-1 ≤ Nat.primeCounting' n :=
  (read (n := n) (known (o,c) member) bounds).ge

theorem fromAnchor {n c : ℕ} (known : F (n/2) = c)
    (bounds : 24301 ≤ n ∧ n-1 < 24301^2 ∧ n/2 = n/2 := by decide) :
    c+2700-1 ≤ Nat.primeCounting' n := (read (n := n) known bounds).ge

end W854.Hybrid`;
  add("hybrid windows",h.slice(0,cutoff).replace(/\bwideSeal\b/g,"ForwardRanks854.Table.certifyBlock")+conversion);
  add("rough counts",source.RoughAnchors);
  add("anchor counts",source.AnchorAssembly);
  // The assembly contains references to checked constants only.
  const assembly = source.IndexedAssembly.replaceAll("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 6000000 in\n", "");
  add("semiprime assembly", assembly);
  const numDeclarations=[...h.matchAll(/^theorem (q(?:16|17|18|19)_\d+) \(anchors : AnchorCounts\) : Nat\.primeCounting' (\d+) = (\d+) :=\n  read \(n := \d+\) \((?:(b\d+) anchors \((\d+),(\d+)\) \(by decide\)|(a\d+) anchors)\) \(by decide\)$/gm)];
  if(numDeclarations.length!==817)throw Error("Missing hybrid rank declarations: "+numDeclarations.length);
  const terms=new Map(numDeclarations.map(([,q,n,rank,b,o,c,a])=>[q,b?
    `fromMask (n := ${n}) (${b} anchors) ${o} ${c}`:
    `fromAnchor (n := ${n}) (${a} anchors)`]));
  let outer=source.CanonicalHybrid.replace("open W854.Forward\n","open W854.Forward W854.Hybrid\n\nprivate abbrev anchors := W854.IndexedAssembly.exactAnchors\n");
  let count=0;
  outer=outer.replace(/\(W854\.Hybrid\.(q(?:16|17|18|19)_\d+) W854\.IndexedAssembly\.exactAnchors\)\.ge/g,(_,q)=>{count++;return terms.get(q)});
  if(count!==817)throw Error("Incomplete terminal requirements");
  add("registered trajectory",outer);
  const wrapped=sections.map(m=>`section\n\n${m.contents}\n\nend`).join("\n\n");
  const lean=header[0]+"\nimport Mathlib\n"+header.slice(1).filter(h=>h!=="import Mathlib").join("\n")+"\n\n"+wrapped+"\n";
  return {lean,sections:sections.map(x=>[x.name,unescape(encodeURIComponent(x.contents)).length]),rowCount:count};
}

module.exports = {packHybrid};

if (require.main === module) {
  const fs = require('node:fs'), path = require('node:path');
  const read = file => fs.readFileSync(path.join(__dirname, file), 'utf8');
  const names = ["SmallWheel","W854ShortPeriod","W854MeisselBridge","IndexedPairs","IndexedTable","IndexedGroup0","IndexedGroup1","IndexedGroup2","IndexedGroup3","IndexedGroup4","IndexedGroup5","IndexedGroup6","IndexedGroup7","RoughAnchors","HybridRanks","AnchorAssembly","IndexedAssembly","CanonicalHybrid"];
  const files = Object.fromEntries(names.map(n => [n, read(n + '.lean')]));
  const id = 'OeisA247824.conjecture_2.R2.H2.R1.H1';
  const wide = read('../wide/' + id + '.lean');
  const result = packHybrid(files, wide);
  if (result.lean !== read('compact/' + id + '.lean')) throw Error('Generated exact source differs');
  console.log(JSON.stringify({requirements:result.rowCount,bytes:Buffer.byteLength(result.lean,'utf8')}));
}
