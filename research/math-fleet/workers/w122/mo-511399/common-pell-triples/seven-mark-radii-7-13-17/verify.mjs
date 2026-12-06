import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {makeCurve,heights,constants,arithmeticBounds,saturate,isogenyChecks} from '../eleven-five-mark-classes/group.mjs';
import {logarithmBounds} from '../eleven-five-mark-classes/logarithms.mjs';
import {searchCharts} from '../eleven-five-mark-classes/charts.mjs';
import {selmer,globalClass,span,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const r=read('certificate.json'),all=r.marked,cfg={...all,gens:r.indices.map(i=>all.gens[i])};
const {roots,gcd}=makeCurve(cfg),[,p,q]=roots,labels=[-1n,...cfg.primes.map(BigInt)];
for(const l of cfg.primes){assert.ok(l>=2);for(let t=2;t*t<=l;t++)assert.notEqual(l%t,0);}
for(const u of [2n*p,q,q-p]){let k=u;for(const l of labels.slice(1))while(k%l===0n)k/=l;assert.equal(k,1n);}
function kum(points){const classes=[];for(const [x,y,d]of [...roots.slice(0,2).map(v=>[v,0n,1n]),...points.map(row=>row.map(BigInt))]){
 assert.equal(y*y,roots.reduce((v,t)=>v*(x-t*d*d),1n));classes.push(globalClass(x,d,roots,labels));}return classes;}
assert.deepEqual(kum(all.gens).map(String),r.kummer);assert.equal(span(kum(cfg.gens)).size,128);
assert.equal(selmer(cfg).rankBound,5);
assert.deepEqual(isogenyChecks(cfg),r.isogeny);assert.equal(Object.values(r.isogeny.torsionCounts).reduce((g,n)=>gcd(g,BigInt(n)),0n),4n);
for(const d of [p*q,q*(q-p)])assert.notEqual(squareRoot(d)**2n,d);
const K=2n**16n*3n**4n*5n**4n;assert.ok(q*(q-p)**2n>K*2n**65n);
const gram=heights(cfg).box,con=constants(gram);assert.deepEqual(gram,r.gram);assert.deepEqual(con,r.constants);
assert.ok(60n**2n*BigInt(con.upperDet)*100n**4n*8n**5n<84n**2n*314n**4n*15n**5n*BigInt(con.scale)**5n);
const sat=saturate(cfg,83,9000);assert.deepEqual(sat,r.saturation);
for(let l=3;l<=83;l+=2){let prime=true;for(let t=2;t*t<=l;t++)if(l%t===0)prime=false;if(prime)assert.equal(sat[l].length,5);}
const C=arithmeticBounds(cfg).Cplus,lg=logarithmBounds(cfg,con,C);assert.deepEqual(lg,read('logarithms.json'));const scan=searchCharts(cfg,gram,lg,C);assert.deepEqual(scan,r.scan);
assert.deepEqual(allModels(scan,factorEngine()),r.divisors);
let tested=0;for(const item of scan.eligible){const [n,d]=item.slice(-2).map(BigInt);for(let k=2n;k*q*d<n;k++){tested++;assert.ok(k*(n-p*d)%(n-k*p*d)!==0n||k*(n-q*d)%(n-k*q*d)!==0n);}}
assert.equal(tested,170);console.log(JSON.stringify({rank:5,markedSections:7,wordBound:lg.coefficientBound,eligible:scan.eligible.length,tested,positiveIntegralModels:r.divisors.models}));
