import {readFileSync} from "node:fs";

function aggregateSerial(source,{groups=1,tailCount=47}={}) {
  if(!Number.isInteger(groups)||!Number.isInteger(tailCount)||groups<1||groups>tailCount||tailCount>47)
    throw Error("requires 1 <= groups <= tail count <= 47");
  const marker=source.indexOf("/-- The 86 positive indices");
  const sections=source.slice(0,marker).split(/(?=^private abbrev p\d+ := Packet )/m);
  const small=sections.shift(),tail=source.slice(marker);
  const prototypes=sections.map(part=>{
    const pred=/^private abbrev (p\d+) := Packet (\d+)/.exec(part);
    const tile=[...part.matchAll(/^private theorem (h\d+_\d+) : (p\d+ 0 \d+ \d+) := ((?:tested|extend) [^\n]*)$/gm)];
    const finish=/private theorem ranked_(\d+) : prime (\d+) = (\d+) :=\n  (ranked [^\n]*)\n    (h\d+_\d+ \(by decide \+kernel\))/.exec(part);
    if(!pred||!tile.length||!finish||pred[2]!==finish[1]||finish[1]!==finish[3])throw Error("unrecognized serial proof");
    return {pred:pred[0],prime:finish[1],rank:finish[2],tiles:tile.map(t=>t.slice(1)),finish:finish[4]+" "+finish[5]};
  });
  if(prototypes.length!==47)throw Error("missing roots");
  const roots=prototypes.slice(-tailCount),partial=tailCount<47;
  const header=partial?small.slice(0,small.indexOf("private theorem at_small")):small;
  const out=[header.trimEnd(),"","private abbrev aggregateState0 : Prop := True"];
  for(const [i,root] of roots.entries()){
    out.push(root.pred,"private abbrev aggregateState"+(i+1)+" : Prop := aggregateState"+i+
      " ∧ prime "+root.rank+" = "+root.prime);
  }
  const allTiles=roots.reduce((n,r)=>n+r.tiles.length,0),bounds=[];
  let offset=0,used=0;
  for(let group=0;group<groups;group++){
    const start=offset,cls=[];
    while(offset<roots.length-(groups-group-1)) {
      const row=roots[offset],cost=row.tiles.length,target=(group+1)*allTiles/groups;
      if(cls.length && group+1<groups && Math.abs(used-target)<=Math.abs(used+cost-target))break;
      cls.push(row);used+=cost;offset++;
    }
    if(!cls.length)throw Error("empty group");
    const top="verifiedGroup"+group;
    out.push("","set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in",
      "private theorem "+top+" : aggregateState"+offset+" := by",
      "  have prefix"+start+" : aggregateState"+start+" := "+(group===0?"True.intro":"verifiedGroup"+(group-1)));
    for(const [i,root] of cls.entries()) {
      const n=start+i;
      out.push("  have prefix"+(n+1)+" : aggregateState"+(n+1)+" := by");
      for(const [name,ty,proof] of root.tiles)out.push("    have "+name+" : "+ty+" := "+proof);
      out.push("    exact ⟨prefix"+n+", "+root.finish+"⟩");
    }
    out.push("  exact prefix"+offset);
    bounds.push({start,end:offset,tiles:cls.reduce((n,r)=>n+r.tiles.length,0)});
  }
  if(offset!==roots.length)throw Error("incomplete group assembly");
  if(partial){
    out.push("","theorem checkedTail : aggregateState"+offset+" := verifiedGroup"+(groups-1),
      "","end A257926Finite.Legendre","");
  } else {
    out.push("","private theorem collected"+offset+" : aggregateState"+offset+" := verifiedGroup"+(groups-1));
    for(let i=roots.length;i>=1;i--) {
      out.push("private theorem ranked_"+roots[i-1].prime+" : prime "+roots[i-1].rank+" = "+roots[i-1].prime+
        " := collected"+i+".2");
      if(i>1)out.push("private theorem collected"+(i-1)+" : aggregateState"+(i-1)+" := collected"+i+".1");
    }
    out.push("",tail);
  }
  return {source:out.join("\n"),roots:roots.length,tiles:allTiles,bounds};
}
const args=process.argv.slice(2),options={};
for(let i=0;i<args.length;i++){
  const key=args[i];
  if(key!=="--groups"&&key!=="--tail")throw Error("usage: node aggregate-serial.mjs [--groups N] [--tail N]");
  options[key==="--groups"?"groups":"tailCount"]=Number(args[++i]);
}
const source=readFileSync(new URL("./SolutionSerialNormal.lean",import.meta.url),"utf8");
process.stdout.write(aggregateSerial(source,options).source);
