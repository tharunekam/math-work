import {cyclotomic} from '../../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs';

import {readFileSync} from 'node:fs';
function distinctCoreLabels(K,core){return core.map((c,idx)=>{const x=c.words.map(w=>w.reduce((z,j)=>K.add(z,K.z(j)),K.zero));const vals=[];for(const {edge:[i,j]} of c.nonunitPairs){const w=K.sub(x[i],x[j]),norm=K.U.reduce((a,h)=>K.mul(a,K.sigma(w,h)),K.one),abs=K.mul(w,K.sigma(w,29));vals.push({i,j,norm:K.key(norm),len:K.key(abs)});}if(vals.length!==3||new Set(vals.map(x=>x.len)).size!==3||vals.some(v=>v.norm!==K.key(K.cn(16))))throw Error('nonunit core');return {sample:idx,vals};});}
const core=JSON.parse(readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(distinctCoreLabels(cyclotomic(30),core),null,2));
