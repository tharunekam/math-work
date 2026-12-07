import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {range,smooth,fixedK,gcdFront,realize} from './reciprocal.mjs';
import {altG} from './independent-gcd.mjs';
const data=JSON.parse(readFileSync(new URL('./reciprocal-result.json',import.meta.url),'utf8'));
const mode=process.argv[2]||'all',selected=process.argv[3]===undefined?null:Number(process.argv[3]);
assert(['all','range','literal','smooth','gcd','independent','origins'].includes(mode));
const run=(tag,i)=>mode==='all'||(mode===tag&&(selected===null||selected===i));
const sorted=x=>x.map(r=>JSON.stringify(r)).sort();
for(const[i,expected]of data.K.entries())if(run('range',i))assert.deepEqual(range(expected.first,expected.last),expected);
for(const[i,expected]of data.literal.entries())if(run('literal',i)){const z=range(expected.first,expected.last,true);assert.equal(z.visits,expected.visits);
 const e=data.K[i];for(const k of ['hist','factorPairs','systems','incidences'])assert.deepEqual(z[k],e[k]);for(const k of ['rich','marks'])assert.deepEqual(sorted(z[k]),sorted(e[k]));}
const sel=smooth();assert.equal(sel.length,data.additional.length);for(const[i,e]of data.additional.entries())if(run('smooth',i)){const[K,f]=sel[i],z=fixedK(K,f,6);assert.deepEqual([K,z.visits,z.systems,z.incidences,z.hist,z.rich,z.marks],e);}
for(const[i,e]of data.gcd.entries())if(run('gcd',i))assert.deepEqual(gcdFront(e.first,e.last),e);
for(const[i,e]of data.independent.entries())if(run('independent',i))assert.deepEqual(altG(e.low,e.high),e);
if(run('origins',0)){const rows=data.gcd.flatMap(r=>r.matches);assert.equal(rows.length,1);assert.deepEqual(realize(rows[0]),data.unique);
 const aggregate=data.independent.flatMap(r=>r.passing);assert.deepEqual(aggregate,[{g:95040,k:15,v:330,ratio:'2/11',m:6}]);
 const [a,b,c]=[1n,5n,26n],L=91439960996127563820n,K=398155546046349055879362752474674904400n,V=80396792951666636283332863480463201850n;let O,S;
 for(const[x,y]of [[0n,1n],[1n,18n],[4n,105n],[24n,1375n],[97n,10962n],[17480760n,833320674911n]]){assert.equal((1n+a*x)*(1n+b*x)*(1n+c*x),y*y);const A=1n+a*x,B=1n+b*x;
 const k=L*A/y,l=a*L*y/((c-b)*A),w=a*L*A*B/((b-a)*y),n=a*L*y/(c*A*B);assert(k*l===K&&n*w===V&&K*(w-n)===V*(k+l));const Z=K+l*w;if(x===0n){O=Z;S=O/a;}assert.equal(Z,O+S*x);}
}
console.log(JSON.stringify({mode,selected,success:true}));
