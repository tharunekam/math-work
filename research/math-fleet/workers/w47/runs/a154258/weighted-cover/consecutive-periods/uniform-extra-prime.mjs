// Run: node uniform-extra-prime.mjs at-least-two-exceptional.mjs at-least-two-exceptional.json exceptional-periods-refined.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function main(files){
 const [src,prior,red,tern,towers]=[files[0],...files.slice(1).map(JSON.parse)];
 const sha=createHash('sha1').update('blob '+Buffer.byteLength(src)+'\0').update(src).digest('hex');
 if(sha!=='c6ccbc3d2e1ae5d69f668a1b3ad7fab0afc878e2')throw Error('prior verifier');
 const tools=new Function(src.slice(src.indexOf('const PROOFS='),src.indexOf('const inputs='))+';return {geometry,projected}')(),K=1000000n,S=1n<<72n,Z=1n<<60n;
 const trim=(n,s)=>String(BigInt(n)-(s+K-1n)/K);
 const jc=q=>towers.joint.find(x=>x.q===q);
 const base={2:prior.dyadic_survival.map(x=>trim(x,Z)),3:{grid:tern.joint.cells,min:tern.joint.lower,den:6561,survive:trim(prior.ternary_survival,S)},
 5:{grid:jc(5).cells,min:jc(5).lower,den:jc(5).den,survive:trim(red.quinary.survive,S)},
 7:{grid:jc(7).cells,min:jc(7).lower,den:jc(7).den,survive:trim(towers.q57.find(x=>x.q===7).survive,S)}};
 const residual=tools.geometry(red.exceptional,base).filter(x=>!x.removed).map(x=>x.d);
 const audited=new Set(prior.checked_factorizations.map(x=>x.d));if(!residual.every(d=>audited.has(d)))throw Error('incomplete finite audit');
 const checks=[];for(const {d,exact} of prior.checked_factorizations)for(const [p,T] of exact){const r=tools.projected(p,T,d,base);if(r.totals.some(x=>x.unresolved.length))throw Error('unresolved');
 checks.push({d,p,T,den:r.den,high:r.totals.map(x=>x.high)})}
 return {simultaneous_trim_denominator:String(K),orders:residual,checks};
}
const files=process.argv.slice(2).map(s=>readFileSync(s,'utf8'));console.log(JSON.stringify(main(files),null,2));
