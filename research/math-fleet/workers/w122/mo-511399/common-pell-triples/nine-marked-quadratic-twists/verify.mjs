import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {selmer,globalClass,span} from '../five-mark-1-2-53/split-descent.mjs';
import {makeCurve,heights,constants,isogenyChecks,saturate,arithmeticBounds} from '../eleven-five-mark-classes/group.mjs';
import {logarithmBounds} from '../eleven-five-mark-classes/logarithms.mjs';
import {searchCharts} from '../eleven-five-mark-classes/charts.mjs';
import {factorEngine,allModels} from '../origin-catalog/origin-catalog.mjs';
function minimumTwistHeight(cfg,heightEighths) {
 const {gcd,sqrt}=makeCurve(cfg),{hh}=heights(cfg,true),p=BigInt(cfg.p),q=BigInt(cfg.q);
 
 let K=1n;
 for(const s0 of cfg.primes){const s=BigInt(s0);let e=0;
 const vals=[p,q,q-p].map(gap=>{let t=0;while(gap%s===0n){gap/=s;t++;}return t;}).sort((a,b)=>a-b);e=vals[2];
 if(e===0)throw Error('prime list check');
 if(vals[0]>0){if(vals[0]!==1)throw Error('non-squarefree twist');continue;}
 else if(s===2n) K*=s**BigInt(2*e+2);
 else if(e>1) K*=s**BigInt(2*e);
 }
 // Use log(2)>0.693 to enclose exp(24 times the trial height).
 const upper=(2n**BigInt(Math.ceil(3*heightEighths*1000/693)))*K*q*q/((q-p)**2n);
 let lo=0n,hi=1n;while(hi**3n<=upper)hi*=2n;
 while(lo+1n<hi){const mid=(lo+hi)/2n;if(mid**3n<=upper)lo=mid;else hi=mid;}
 const maxN=lo, maxD=sqrt(maxN/q), maxU=sqrt(maxN);
 if(maxN>2000000000000000n)throw Error('enumeration bound');
 const ip=Number(p),iq=Number(q),aMax=Number(maxU),dMax=Number(maxD),records=[];
 let pairs=0;
 for(let d=1;d<=dMax;d++)for(let a=Number(sqrt(q*BigInt(d*d)));a<=aMax;a++){
 const n=a*a,dd=d*d;if(n<=iq*dd)continue;pairs++;
 const b=Number(sqrt(BigInt(n-ip*dd))),c=Number(sqrt(BigInt(n-iq*dd)));
 if(b*b!==n-ip*dd||c*c!==n-iq*dd||gcd(BigInt(a),BigInt(d))!==1n)continue;
 const P=[BigInt(n),BigInt(a)*BigInt(b)*BigInt(c),BigInt(d)];
 const range=hh(P);if(range[0]<=(500000n*BigInt(heightEighths)))throw Error('lower height too small '+P+' '+range);
 records.push({abscissa:[n,dd],lowerHeight:String(range[0])});
 }
 return {K:String(K),maxN:String(maxN),maxD:String(maxD),pairs,records};
}

function checkTwist(rec,log){
 const {shape,d,cfg,descent,V,ht,k,isog,mu,range,b,sat,row,models}=rec,n=cfg.gens.length;
 assert.equal(cfg.p,d*shape[0]);assert.equal(cfg.q,d*shape[1]);
 const {roots,gs,gcd,sqrt}=makeCurve(cfg),[,p,q]=roots,labels=[-1n,...cfg.primes.map(BigInt)];
 assert.equal(gcd(p,q),BigInt(d));for(let l=2;l*l<=d;l++)assert.ok(d%(l*l)!==0);
 for(const gap of [2n*p,q,q-p]){let z=gap;for(const l of cfg.primes){for(let i=2;i*i<=l;i++)assert.ok(l%i!==0);while(z%BigInt(l)===0n)z/=BigInt(l);}assert.equal(z,1n);}
 for(const [x,y,z] of gs)assert.equal(y*y,roots.reduce((t,e)=>t*(x-e*z*z),1n));
 const a=selmer(cfg);assert.deepEqual(a,descent);assert.equal(a.rankBound,n);
 const vs=[...roots.slice(0,2).map(x=>[x,0n,1n]),...gs].map(([x,y,z])=>globalClass(x,z,roots,labels));assert.deepEqual(vs,V);assert.equal(span(vs).size,2**(n+2));
 assert.deepEqual(isogenyChecks(cfg),isog);assert.equal(Object.values(isog.torsionCounts).reduce((a,v)=>gcd(a,BigInt(v)),0n),4n);
 for(const g of [p*q,q*(q-p)])assert.notEqual(sqrt(g)**2n,g);
 assert.deepEqual(heights(cfg).box,ht);assert.deepEqual(constants(ht),k);assert.deepEqual(minimumTwistHeight(cfg,mu),range);
 assert.equal(mu,8);const A=[0,1,4,6,32][n],j=BigInt(Math.floor(n/2));assert.ok(BigInt(A)**2n*BigInt(k.upperDet)*100n**(2n*j)<BigInt(b+1)**2n*314n**(2n*j)*BigInt(k.scale)**BigInt(n));
 assert.deepEqual(saturate(cfg,b,15000),sat);for(const u of Object.values(sat))assert.equal(u.length,n);
 const {Cplus}=arithmeticBounds(cfg);assert.deepEqual(logarithmBounds(cfg,k,Cplus),log);assert.deepEqual(searchCharts(cfg,ht,log,Cplus),row);
 assert.deepEqual(allModels(row,factorEngine()),models);
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const seed=read('../all-five-twist-pools/twist-inputs.json'),expected=seed.seedShapes.filter(z=>seed.shapes.some(a=>a.p===z.p&&a.q===z.q)).flatMap(z=>Object.keys(z.extra).filter(d=>d!==z.native).map(d=>[z.p,z.q,Number(d)]));
const recs=read('classes.json');assert.deepEqual(recs.map(z=>[...z.shape,z.d]),expected);
let num=0;for(const r of recs){checkTwist(r,read('log-'+r.d+'.json'));for(const m of r.models.models){assert.equal(m.marks.length,1);num++;}}
assert.equal(num,10);console.log(JSON.stringify({completeClasses:recs.length,primitiveTriples:num,maxMarks:1}));
