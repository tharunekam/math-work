import {readFileSync,writeFileSync} from 'node:fs';
import {resolve} from 'node:path';

const [root,group]=process.argv.slice(2);
const order=["Elementary","CubicOrder","CubicFundamental","CubicLift","Thue82","ReducedFormBox","Gauss82","QuadraticBridge","QuadraticUnits","SmallNormDescent","UnitExclusion","Composition"];
const groups={
  arch:['CubicOrder','CubicFundamental'],
  modular:['CubicOrder','CubicLift'],
  forms:['Elementary','Gauss82','QuadraticBridge','QuadraticUnits'],
  box:['ReducedFormBox','SmallNormDescent']
};
const modules=groups[group];
if(!modules) throw Error('Unknown proof group '+group);
const assemble=function assemble(modules) {
  const out = ["import OMAReductions.R_oeis_a075788_R1_H3_R1", "import Mathlib", ""];
  for (const [name, raw] of modules) {
    let s = raw.replace(/^import .*\n/gm, "").replace(/^#print axioms .*\n?/gm, "").trim();
    if (name === "CubicOrder") {
      s = s.replace("@[ext] structure Cubic", "structure Cubic").replace(
        "namespace Cubic\n",
        "namespace Cubic\n\ntheorem coord_ext {x y : Cubic} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by\n  cases x\n  cases y\n  congr\n"
      );
    }
    if (name === "CubicOrder" || name === "CubicLift") s = s.replaceAll("Cubic.ext", "Cubic.coord_ext");
    if (name === "CubicLift") {
      s = s.replace(/^set_option (maxRecDepth 65536|maxHeartbeats 0)\n/gm, "");
      s = s.replace(/^(?=(?:private )?(?:theorem|def) )/gm, "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n");
    }
    if (name === "Elementary") {
      s = s.replace(/theorem common_divisor_eq_one[\s\S]*?(?=theorem unweighted_cube)/, "");
      s = s.replace(/theorem negative_integral_point[^\n]*\n/, "");
    }
    out.push(s, "");
  }
  return out.join("\n");
};
const read=name=>[name,readFileSync(resolve(root,'research',name+'.lean'),'utf8')];
const exact=readFileSync(resolve(root,'submission','oeis-a075788.R1.H3.R1.H2.lean'),'utf8');
if(assemble(order.map(read))!==exact) throw Error('Working modules disagree with submission');
const canonical=exact.split('\n');
const diagnostic=['import Mathlib',''];
const map=[];
for(const name of modules){
  const lines=assemble([read(name)]).split('\n').slice(3,-1);
  const needle=lines.join('\n');
  const offset=exact.indexOf(needle);
  if(offset<0||exact.indexOf(needle,offset+1)>=0) throw Error('Module boundaries are ambiguous: '+name);
  const submitFirst=exact.slice(0,offset).split('\n').length;
  const debugFirst=diagnostic.length+1;
  if(canonical[submitFirst-1]!==lines[0]) throw Error('Line map disagreement');
  map.push({name,debugFirst,submitFirst,lines:lines.length});
  diagnostic.push(...lines,'');
}
writeFileSync('Part.lean',diagnostic.join('\n'));
writeFileSync('map.json',JSON.stringify(map,null,2)+'\n');
