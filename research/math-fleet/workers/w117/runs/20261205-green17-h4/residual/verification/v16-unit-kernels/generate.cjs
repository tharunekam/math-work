/* Run from residual: node verification/v16-unit-kernels/generate.cjs */
const fs=require('node:fs');
function derive(cnf,report){
 const A=(x,m)=>{if(!x)throw Error(m)},db=[null,...cnf.trim().split(/\r?\n/).slice(1).map(x=>x.trim().split(/\s+/).map(Number).slice(0,-1))];A(db.length===21603,"cnf");
 const origin=[null];function add(name,cl){A(JSON.stringify(db[origin.length])===JSON.stringify(cl),"origin mismatch "+origin.length);origin.push(name)}
 for(const [name,len,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/len);d++)for(let a=0;a<278-len*d;a++)add("."+name+" "+(d-1)+" "+a,Array.from({length:len+1},(_,i)=>pol*(a+i*d+1)));
 for(let d=1;d<=139;d++)add(".pair "+(d-1),[-(279-2*d),-(279-d)]);add(".end277",[-278]);add(".end276",[-277]);add(".witness",Array.from({length:15},(_,i)=>262+i));A(origin.length===21603,"geometry");
 function replay(g,hints){let as=new Set(g);A(as.size===g.length&&!g.some(x=>as.has(-x)),"guard");const reasons=new Map(g.map(x=>[x,null]));for(let j=0;j<hints.length;j++){let ix=hints[j],c=db[ix];A(c,"hint range");A(!c.some(x=>as.has(x)),"satisfied");let free=c.filter(x=>!as.has(-x));if(!free.length){A(j===hints.length-1,"early");return reasons}A(free.length===1,"nonunit");as.add(free[0]);reasons.set(free[0],ix)}throw Error("no conflict")}
 const records=[];for(const row of report.conditional_propagation.additional_rows.filter(x=>x.dependencies.length===0)){
  A(row.clause.every((x,i)=>x===-row.guard[i])&&row.clause.length===row.guard.length,"negation");
  const reasons=replay(row.guard,row.hints),used=new Set([row.hints.at(-1)]),prem=new Set();
  function need(l){A(reasons.has(l),"missing reason");const ix=reasons.get(l);if(ix===null){prem.add(l);return}if(used.has(ix))return;used.add(ix);for(let x of db[ix])if(x!==l)need(-x)}
  for(let x of db[row.hints.at(-1)])need(-x);
  const premises=row.guard.filter(l=>prem.has(l)),hints=row.hints.filter(ix=>used.has(ix));A(hints.length===used.size,"hint duplicate");replay(premises,hints);
  // Independently replay the actual sparse UnitCertificate with guard units first.
  let local=[...premises.map(x=>[x]),...hints.map(i=>db[i])],as=new Set();for(let j=0;j<local.length;j++){let c=local[j];A(!c.some(x=>as.has(x)),"sparse satisfied");let f=c.filter(x=>!as.has(-x));if(!f.length){A(j===local.length-1,"sparse early");break}A(f.length===1&&j<local.length-1,"sparse nonunit/no conflict");as.add(f[0])}
  records.push({id:row.id,guard:row.guard,premises,hints,original_hints:row.hints.length,origins:hints.map(i=>origin[i])});
 }
 A(records.length===47,"47 original-only rows");
 const lits=g=>"["+g.map(x=>"("+(Math.abs(x)-1)+", "+(x>0?"true":"false")+")").join(", ")+"]";
 const modules=[];for(let j=0;j<records.length;j+=8){let group=records.slice(j,j+8),name="V16Unit"+String(j/8).padStart(2,"0");let source=`import HistoricalUnitCore\n\nnamespace Green17Bridge.Historical.${name}\nopen Green17Bridge.Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-- Original-only unit refutations with dependency-sliced assumptions. -/\ndef entries : List UnitCertificate := [\n${group.map(x=>`  ⟨${lits(x.guard)}, ${lits(x.premises)}, [${x.origins.join(", ")}]⟩`).join(",\n")}\n]\n\ntheorem provenance : entries.all UnitCertificate.validOrigins = true := by decide +kernel\ntheorem replays : entries.all UnitCertificate.validReplay = true := by decide +kernel\n\ndef guards : List (List (Literal Nat)) := entries.map UnitCertificate.guard\n\ntheorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=\n  excluded_of_checked_group entries provenance replays\n\nend Green17Bridge.Historical.${name}\n\n#print axioms Green17Bridge.Historical.${name}.excludes\n`;modules.push({name,ids:group.map(x=>x.id),source})}
 return {records,modules};
}
const r=derive(fs.readFileSync('inputs/formula.cnf','utf8'),JSON.parse(fs.readFileSync('verification/composition/v16-accepted-components.json','utf8'))); for(const m of r.modules)fs.writeFileSync('verification/v16-unit-kernels/'+m.name+'.lean',m.source); console.log(JSON.stringify(r.records));
