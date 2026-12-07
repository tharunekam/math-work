'use strict';
const {partition,materialize}=require("./plan-original-rows.cjs");
function runFixtures(){
  let trees=0,rowsChecked=0,subtrees=0,generatedPages=0,withJoin=0,rejections=0;
  function fixture(seed,depth){
    let s=seed>>>0;const rnd=()=>(s=(Math.imul(s,1664525)+1013904223)>>>0);
    const rows=[],key=951,prefix="tree0951x";let n=0;
    function gen(d){
      const ar=d===0?0:(rnd()%8<2?0:(rnd()%4===0?1:2));
      const cs=[];for(let i=0;i<ar;i++)cs.push(gen(d-1));
      const name=prefix+String(n++).padStart(4,"0");
      // This fixture exercises declaration references and locality, not a Lean checker.
      rows.push("private theorem "+name+" : Synthetic "+d+" := "+(ar?"combine "+cs.join(" "):"by decide +kernel"));return name;
    }
    return {key,root:gen(depth),rows};
  }
  for(let seed=1;seed<=250;seed++){
    const o=fixture(seed,3+seed%13);const cfg={subtreeRows:1+seed%17,bundleRows:17+seed%53,pageRows:1+seed%13};
    const p=partition(o,cfg),source=materialize(o,p),all=new Set(),loaded=new Map();
    for(const page of p.pages){
      const visible=new Set();for(const imp of page.imports){
        if(imp==="Fibre21Scores")continue;
        if(!loaded.has(imp))throw Error("bad import");
        for(const name of loaded.get(imp))visible.add(name);
      }
      const emitted=source[page.name+".lean"].split("\n").filter(s=>s.startsWith("theorem "));
      if(emitted.length>cfg.pageRows||emitted.length!==page.ids.length)throw Error("page capacity");
      emitted.forEach((line,i)=>{
        const id=page.ids[i],refs=line.match(/\btree0951x\d+\b/g);
        if(all.has(id)||line!==(o.rows[id].replace(/^private /,""))||refs.slice(1).some(q=>!visible.has(q)))throw Error("altered or unavailable proof");
        all.add(id);visible.add(refs[0]);
      });loaded.set(page.name,visible);
    }
    if(all.size!==o.rows.length||!loaded.get(p.rootModule).has(o.root)||p.parts.some(b=>b.count>cfg.bundleRows))throw Error("lost root or bundle size");
    trees++;rowsChecked+=all.size;generatedPages+=p.pages.length;subtrees+=p.parts.reduce((a,b)=>a+b.roots.length,0);withJoin+=Number(p.join.count>0);
  }
  const leaf="private theorem tree0951x0000 : T := by decide +kernel";
  for(const bad of [
    {key:951,root:"wrong",rows:[leaf]},
    {key:951,root:"tree0951x0001",rows:[leaf,"private theorem tree0951x0001 : T := by decide +kernel"]},
    {key:951,root:"tree0951x0001",rows:[leaf,"private theorem tree0951x0001 : T := f tree0951x0000 tree0951x0000"]},
    {key:951,root:"tree0951x0000",rows:["private theorem tree0951x0000 : T := tree0951x0001"]}]) {
    try{partition(bad);}catch(_){rejections++;continue;}throw Error("accepted malformed data");
  }
  if(!withJoin)throw Error("no nontrivial join");
  return {syntheticTrees:trees,originalRowsCompared:rowsChecked,subtreeRoots:subtrees,generatedPages,nonemptyJoins:withJoin,malformedTreesRejected:rejections,kernelRun:false};
}
console.log(JSON.stringify(runFixtures(),null,2));
