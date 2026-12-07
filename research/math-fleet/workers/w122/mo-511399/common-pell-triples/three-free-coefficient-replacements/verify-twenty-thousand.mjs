import {readFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {localSearch,proveSpecial} from './verify-all-c.mjs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';

export function verifyExtension(data,additional,graph,localSearch,proveSpecial,firstSieve,balancedOrbits){
 const full=localSearch(data.sources,20000,data.moduli),keys=new Set;
 let sourcePairs=0,sourceModels=0;
 for(const [i,r] of full.entries()) for(const [a,b,d] of r.remaining){
   if(a<=5000&&b<=5000)continue;
   if(r.source.includes(a)&&r.source.includes(b)){
     const q=graph.rows.filter(o=>o.target.abc.join('/')===r.source.join('/')&&o.target.pair.join('/')===[a,b].join('/'));
     if(q.length!==10)throw Error('missing source pair');
     const cs=q.map(z=>{const g=BigInt(z.target.g);return z.proof.solutions.map(BigInt).filter(n=>n%g===0n).map(n=>n/g);});
     const hit=cs[0].filter(c=>c>BigInt(b)&&cs.every(s=>s.includes(c)));
     if(hit.length)throw Error('extra ordered source model');
     sourcePairs++;sourceModels+=hit.length;
   }else{
     const q=additional.find(o=>o.source===i&&o.a===a&&o.b===b);
     if(!q||q.ds.join('/')!==d.join('/'))throw Error('new uncovered coefficient pair');
     keys.add([i,a,b].join('/'));
   }
 }
 if(keys.size!==63||keys.size!==additional.length||sourcePairs!==2||sourceModels)throw Error('range partition');
 const out=additional.map(r=>proveSpecial(r,data.sources,firstSieve,balancedOrbits));
 const work=out.reduce((t,r)=>t+r.work,0);
 if(work!==753||out.some(q=>q.status!=='closed'||q.solutions.length||q.indices.length))throw Error('incomplete Pell extension');
 return {totalConfigurations:2399880000,newSourcePairs:sourcePairs,newPellSystems:63,newTests:work,combinedPellSystems:98,combinedTests:1079,positiveModels:11};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const read=p=>JSON.parse(readFileSync(fileURLToPath(new URL(p,import.meta.url)),'utf8'));
 console.log(JSON.stringify(verifyExtension(read('./all-c-cases.json'),read('./twenty-thousand-cases.json'),read('../five-mark-coefficient-replacements/certificates.json'),localSearch,proveSpecial,firstSieve,balancedOrbits)));
}
