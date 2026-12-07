import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {integralSignedWordCounts as H} from '../../geometry/signed-integral-word-counts.mjs';
const req=createRequire(import.meta.url),{localCusp}=req('./intrinsic-two-sided-cusp.cjs'),{bruteCusp}=req('./brute-local-cusp-calibration.cjs');
const read=f=>JSON.parse(readFileSync(new URL(f,import.meta.url),'utf8'));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const full=read('./intrinsic-two-sided-cusp-minima.json'),brute=read('./brute-local-cusp-calibration.json');
for(const e of brute){let x=bruteCusp(e.j,e.h,e.delta,e.cap,H),y=localCusp(e.j,e.h,e.delta,e.cap,H);
 if(x.affordable!==y.atBudget||x.exposed!==y.exposed||!same(x.scores,y.scores)||!same({j:e.j,h:e.h,delta:e.delta,cap:e.cap,...x},e))throw Error('independent enumeration');}
let count=0;for(const row of full)for(const e of row){const {j,h,delta,minimum}=e;
 if(minimum!==(h===2?4*j+10:delta===1?4*j+7:j?4*j+8:6))throw Error('formula');
 if(process.argv.includes('--replay')){const below=localCusp(j,h,delta,minimum-1,H),at=localCusp(j,h,delta,minimum,H,{limit:1});for(const [v,z] of [[below,e.below],[at,e.at]])if(!same({visited:v.visited,affordable:v.atBudget,exposed:v.exposed},z))throw Error('census');if(!same(at.examples[0],e.example))throw Error('example');}
 if(e.below.exposed||!e.at.exposed||e.example.score!==minimum)throw Error('minimum');count++;}
if(count!==39||brute.length!==45)throw Error('coverage');console.log(JSON.stringify({exactMinima:count,independentBudgetControls:brute.length}));
