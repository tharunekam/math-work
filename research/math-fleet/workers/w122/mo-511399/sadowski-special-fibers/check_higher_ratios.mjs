import {readFileSync,writeFileSync} from 'node:fs';
import {ellipticRatios,latticeLower} from './archimedean_tools.mjs';
const [seed,index]=process.argv.slice(2);
const name=`${seed}-${index}`;
// JSON integers in file coordinates exceed IEEE-754 precision. Recover these entries from decimal source text.
const data=readFileSync(`higher-exact-${name}.json`,'utf8');const model=JSON.parse(data);
const coeffs=data.match(/^\{"abc":\[([\d,]+)\]/)[1].split(',');
const {points}=JSON.parse(readFileSync(`higher-rank-${name}.json`,'utf8'));
const rf=ellipticRatios({coefficients:coeffs,points},model.runs[0].scaleDigits+150,model.periodDigits);
const result=model.runs.map(other=>{const r=latticeLower(rf,other.scaleDigits,other.heightDigits);if(r.weights.join(',')!==other.weights.join(','))throw new Error('disjoint elliptic logarithm intervals');return r;});
writeFileSync(`higher-independent-${name}.json`,JSON.stringify(result)+'\n');console.log(name,model.cuts,result.map(r=>r.scaleDigits));
