import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
import {makeCurve,heights,constants,arithmeticBounds,minimumHeight,saturate,isogenyChecks} from './group.mjs';
import {logarithmBounds} from './logarithms.mjs';
import {searchCharts} from './charts.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function verifyRank(row){
 const cfg=row.cfg,rank=cfg.gens.length,scale=BigInt(row.modelScale),[a,b,c]=cfg.abc.map(BigInt);
 const {roots,gs,gcd,sqrt}=makeCurve(cfg),[,p,q]=roots;
 assert.equal(p*scale**2n,c*(b-a));assert.equal(q*scale**2n,b*(c-a));
 for(const l of cfg.primes){assert.ok(Number.isInteger(l)&&l>=2);for(let j=2;j*j<=l;j++)assert.ok(l%j!==0);}
 for(const gap of [2n*p,q,q-p]){let z=gap;for(const l of cfg.primes.map(BigInt))while(z%l===0n)z/=l;assert.equal(z,1n);}
 for(const [n,y,d] of gs){assert.ok(d>0n);assert.equal(gcd(n,d),1n);assert.equal(y*y,roots.reduce((f,z)=>f*(n-z*d*d),1n));}
 const S=selmer(cfg);assert.deepEqual(S,row.selmer);assert.equal(S.rankBound,rank);
 const labels=[-1n,...cfg.primes.map(BigInt)],V=[...roots.slice(0,2).map(r=>[r,0n,1n]),...gs].map(([n,y,d])=>globalClass(n,d,roots,labels));
 assert.deepEqual(V,row.kummer);assert.equal(span(V).size,2**(rank+2));
 const iso=isogenyChecks(cfg);assert.deepEqual(iso,row.isogeny);assert.equal(Object.values(iso.torsionCounts).reduce((g,l)=>gcd(g,BigInt(l)),0n),4n);
 for(const u of [p*q,q*(q-p)])assert.notEqual(sqrt(u)**2n,u);
}
function verifyClass(row,lg){
 const cfg=row.cfg,n=cfg.gens.length,box=heights(cfg).box,con=constants(box);
 assert.deepEqual(box,row.gram);assert.deepEqual(con,row.constants);
 assert.deepEqual(minimumHeight(cfg,row.minimum.mu),row.minimum.m);
 const s=row.saturation,scale=BigInt(con.scale),mu=BigInt(row.minimum.mu),b=BigInt(s.b),d=BigInt(con.upperDet);
 const [A,k]=n===4?[32n,2n]:n===5?[60n,2n]:[384n,3n];
 assert.ok(A**2n*d*100n**(2n*k)*8n**BigInt(n)<(b+1n)**2n*314n**(2n*k)*mu**BigInt(n)*scale**BigInt(n));
 const sat=saturate(cfg,s.b,s.lmax);assert.deepEqual(sat,s.sat);
 for(let j=3;j<=s.b;j+=2){let prime=true;for(let p=3;p*p<=j;p+=2)if(j%p===0)prime=false;if(prime)assert.equal(sat[j].length,n);}
 const {Cplus}=arithmeticBounds(cfg);assert.deepEqual(logarithmBounds(cfg,con,Cplus),lg);
 const scan=searchCharts(cfg,box,lg,Cplus);assert.deepEqual(scan,row.scan);
 const m=allModels(scan,factorEngine());assert.deepEqual(m,row.charts);
 return {abc:cfg.abc,rank:n,cap:lg.coefficientBound,primitiveModels:m.models.length,maximum:Math.max(...m.models.map(z=>z.marks.length))};
}
const ids=read('curves.json');for(const id of ids){const r=read('curve-'+id+'.json');verifyRank(r);console.log(JSON.stringify(verifyClass(r,read('logarithms-'+id+'.json'))));}
