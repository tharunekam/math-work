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
import {assemble} from './assemble.mjs';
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
