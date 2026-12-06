import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
import {makeCurve,heights,constants,arithmeticBounds,minimumHeight,saturate,isogenyChecks} from './group.mjs';
import {logarithmBounds} from './logarithms.mjs';
import {searchCharts} from './charts.mjs';

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
for(const rank of [4,5]){
 const data=read('rank-'+rank+'.json'),cfg=data.configuration,lg=read('logarithms-'+rank+'.json');
 const {roots,gs,gcd,sqrt}=makeCurve(cfg),[,p,q]=roots,labels=[-1n,...cfg.primes.map(BigInt)];
 const [a,b,c]=cfg.abc.map(BigInt);
 assert.equal(p,c*(b-a));assert.equal(q,b*(c-a));assert.equal(gcd(p,q),1n);
 for(const gap of [p,q,q-p]){
  let g=gap;for(const z of cfg.primes.map(BigInt))while(g%z===0n)g/=z;
  assert.equal(g,1n);
 }
 for(const [x,y,d] of gs)assert.equal(y*y,roots.reduce((f,z)=>f*(x-z*d*d),1n));
 const S=selmer(cfg);assert.deepEqual(S,data.descent);assert.equal(S.rankBound,rank);
 const vectors=[...roots.slice(0,2).map(r=>[r,0n,1n]),...gs].map(([x,y,d])=>globalClass(x,d,roots,labels));
 assert.deepEqual(vectors,data.kummer);assert.equal(span(vectors).size,2**(rank+2));
 const iso=isogenyChecks(cfg);assert.deepEqual(iso,data.isogeny);
 assert.equal(Object.values(iso.torsionCounts).reduce((a,b)=>gcd(a,BigInt(b)),0n),4n);
 for(const prod of [p*q,q*(q-p)])assert.notEqual(sqrt(prod)**2n,prod);
 const box=heights(cfg).box,k=constants(box);assert.deepEqual(box,data.gram);assert.deepEqual(k,data.constants);
 assert.deepEqual(minimumHeight(cfg,rank),data.minimum);
 const d=BigInt(k.upperDet),scale=BigInt(k.scale);
 if(rank===4){assert.ok(32n**2n*d*100n**4n*4n**4n < 7n**2n*314n**4n*3n**4n*scale**4n);}
 else{assert.ok(60n**2n*d*100n**4n*8n**5n < 24n**2n*314n**4n*9n**5n*scale**5n);}
 const sat=saturate(cfg,rank===4?6:23,14000);assert.deepEqual(sat,data.saturation);
 for(const rows of Object.values(sat))assert.equal(rows.length,rank);
 const {Cplus}=arithmeticBounds(cfg);assert.deepEqual(logarithmBounds(cfg,k,Cplus),lg);
 const scan=searchCharts(cfg,box,lg,Cplus);assert.deepEqual(scan,data.scan);
 const models=allModels(scan,factorEngine());assert.deepEqual(models,data.charts);
 console.log(JSON.stringify({rank,cap:lg.coefficientBound,eligible:scan.eligible.length,models:models.models}));
}
