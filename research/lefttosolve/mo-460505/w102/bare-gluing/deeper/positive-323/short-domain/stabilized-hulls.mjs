import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';

export function makeVectorAlgebra() {
  const V = 2187;
  const plus = new Int16Array(V * V), sub = new Int16Array(V * V);
  const neg = new Int16Array(V), rep = new Int16Array(V);
  for (let x=0;x<V;x++) for (let y=0;y<V;y++) {
    plus[x*V+y]=3*plus[Math.floor(x/3)*V+Math.floor(y/3)]+(x+y)%3;
  }
  for (let x=0;x<V;x++) {neg[x]=plus[x*V+x];rep[x]=Math.min(x,neg[x]);}
  for (let x=0;x<V;x++) for (let y=0;y<V;y++) sub[x*V+y]=plus[x*V+neg[y]];
  return {V,plus,sub,neg,rep};
}


// Each input defect [difference,sum] is required at both signs. Preproved
// nonshort labels restrict which affine three-cycles can generate a plane.
// With no additional short hypotheses, 'bare' is a witness on the input table.
export function stabilizedSearch(rawDefects, forbidden, want = [], algebra = makeVectorAlgebra()) {
  const {V,plus,sub,neg,rep}=algebra;
  const D=new Int16Array(V).fill(-1),nonshort=new Uint8Array(V),open=new Uint8Array(V);
  for(const [d,t]of rawDefects){
    if(!Number.isInteger(d)||d<=0||d>=V||!Number.isInteger(t)||t<0||t>=V||D[d]>=0)throw Error("Invalid signed defect table");
    D[d]=t;if(t!==0)nonshort[rep[d]]=1;
  }
  for(const [d,t] of rawDefects)if(D[neg[d]]!==t)throw Error("A signed difference lacks its opposite");
  for(const d of forbidden){
    if(!Number.isInteger(d)||d<=0||d!==rep[d]||D[d]===0)throw Error("Inconsistent preproved nonshort direction");
    nonshort[d]=1;
  }
  for(const d of want){if(D[d]>=0||nonshort[d])throw Error("Short hypothesis already assigned or disproved");open[d]=1;}
  const mark=new Int32Array(V),touched=new Int32Array(V),eligible=new Int16Array(351),points=new Int16Array(28);
  const usedPeriod=new Int32Array(V),periods=new Int16Array(351),witnesses={};let tick=0,branches=0,baselines=0;
  function hull(a,b,hypothesis,record){
    const current=++tick;
    mark[0]=mark[a]=mark[b]=current;points[0]=0;points[1]=a;points[2]=b;
    let count=3,numPeriods=0,numEligible=0,unknown=false;
    const steps=[],periodBasis=[];
    function insert(z,kind,source1,source2){
      if(mark[z]===current)return false;mark[z]=current;points[count++]=z;
      if(record)steps.push([kind,source1,source2,z]);return count===28;
    }
    extend:for(let i=0;i<count;i++){
      const x=points[i];
      for(let j=0;j<i;j++){
        const y=points[j],delta=sub[x*V+y],r=rep[delta],sum=r===hypothesis?0:D[delta];
        if(sum>=0){
          const z=sub[sum*V+plus[x*V+y]];
          if(insert(z,0,x,y))break extend;
        }else{
          unknown=true;
          if(hypothesis===-1&&open[r]&&touched[r]!==current){touched[r]=current;eligible[numEligible++]=r;}
        }
        if(!nonshort[r]||usedPeriod[r]===current||mark[neg[plus[x*V+y]]]!==current)continue;
        usedPeriod[r]=current;periods[numPeriods++]=r;
        if(record)periodBasis.push([r,x,y,neg[plus[x*V+y]],steps.length]);
        // A noncollinear three-cycle lies in the current plane. Translation by r
        // cyclically permutes its three generators and therefore fixes that plane.
        for(let k=0;k<count;k++){
          const v=points[k];
          if(insert(plus[v*V+r],1,v,r)||insert(sub[v*V+r],1,v,neg[r]))break extend;
        }
      }
      for(let k=0;k<numPeriods;k++){
        const d=periods[k];
        if(insert(plus[x*V+d],1,x,d)||insert(sub[x*V+d],1,x,neg[d]))break extend;
      }
    }
    const code=count>=28?1:(!unknown&&count>3&&count<27)?2:0;
    return record?{code,size:count,seed:[0,a,b],period_basis:periodBasis,steps,closed:code===2?Array.from(points.slice(0,count)).sort((x,y)=>x-y):null}:code!==0?-code:numEligible;
  }
  function sooner(x,y,a,b){return Math.min(x,y)<a||(Math.min(x,y)===a&&Math.max(x,y)<b);}
  for(let a=1;a<V;a++)for(let b=a+1;b<V;b++){
    const ba=sub[b*V+a];if(sooner(neg[a],ba,a,b)||sooner(neg[b],neg[ba],a,b))continue;
    if(!want.length&&D[a]<0&&D[b]<0&&D[ba]<0)continue;
    baselines++;
    const affected=hull(a,b,-1,false);
    if(affected<0)return {bare:hull(a,b,-1,true),baselines,branches,witnesses};
    for(let k=0;k<affected;k++){
      const d=eligible[k];branches++;
      if(hull(a,b,d,false)<0){witnesses[d]=hull(a,b,d,true);open[d]=0;}
    }
  }
  return {bare:null,baselines,branches,witnesses};
}

export function verifyStableCertificate(rawDefects,forbidden,d,proof) {
 const coords=Array.from({length:2187},(_,a)=>[0,1,2,3,4,5,6].map(j=>Math.floor(a/3**j)%3));
 const op=(x,y,k)=>coords[x].reduce((v,u,i)=>v+3**i*((u+k*coords[y][i]+3)%3),0);
 const plus=(x,y)=>op(x,y,1),minus=(x,y)=>op(x,y,-1),neg=x=>minus(0,x),rep=x=>Math.min(x,neg(x));
 const table=new Map(rawDefects),nonshort=new Set(forbidden);
 if(d>=0){if(table.has(d)||nonshort.has(d))throw Error('not an unassigned short hypothesis');table.set(d,0);table.set(neg(d),0);}
 const [a,b,c]=proof.seed,t=plus(plus(a,b),c);
 const pairs=[[a,b],[a,c],[b,c]],nonlinear=pairs.some(([x,y])=>table.has(minus(x,y))&&table.get(minus(x,y))!==t);
 if(!nonlinear&&!(t===0&&nonshort.has(rep(minus(a,b)))))throw Error('unproved seed noncollinearity');
 const points=new Set(proof.seed),used=new Set(),reference=[];
 for(let i=0;i<proof.steps.length;i++){
  for(const [r,x,y,z,when]of proof.period_basis){
   if(when!==i)continue;
   if(![x,y,z].every(pt=>points.has(pt))||x===y||x===z||y===z||plus(plus(x,y),z)!==0||
    rep(minus(x,y))!==r||!(nonshort.has(r)||(table.has(r)&&table.get(r)!==0)))throw Error('unproved period');
   used.add(r);reference.push(r);
  }
  const [kind,x,y,z]=proof.steps[i];
  if(points.has(z)||!points.has(x))throw Error('point provenance mismatch');
  if(kind===0){
   if(x===y||!points.has(y)||table.get(minus(x,y))!==plus(plus(x,y),z))throw Error('invalid Steiner join');
  }else if(kind===1){
   if(!used.has(rep(y))||plus(x,y)!==z)throw Error('invalid plane translation');
  }else throw Error('unknown rule');
  points.add(z);
 }
 if(points.size!==proof.size)throw Error('wrong size');
 if(proof.code===1){if(points.size!==28)throw Error('not oversized');}
 else if(proof.code===2){
  if(points.size<=3||points.size>=27)throw Error('not small');
  for(const x of points)for(const y of points){if(x===y)continue;const v=table.get(minus(x,y));if(v===undefined||!points.has(minus(v,plus(x,y))))throw Error('unclosed');}
 }else throw Error('missing obstruction');
 return {steps:proof.steps.length,periods:reference,size:points.size};
}

export function defectsOfSample(sample) {
  const {V,plus,sub,neg}=makeVectorAlgebra();
  const table=new Map([[1,0],[2,0]]);
  for(const triple of sample.specification){
    const p=triple.map((i,j)=>sample.rows[i].reduce((a,b)=>a*3+b,0)*3+(sample.phases[i]+Number(j===2))%3);
    const t=plus[p[0]*V+plus[p[1]*V+p[2]]];
    for(let k=0;k<3;k++) {const d=sub[p[k]*V+p[(k+1)%3]];table.set(d,t);table.set(neg[d],t);}
  }
  if(table.size!==218)throw Error('Wrong rooted specimen');
  return [...table].sort((a,b)=>a[0]-b[0]);
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const corpus=JSON.parse(readFileSync(process.argv[2]??new URL('./direct-census.json',import.meta.url)));
  const receipt=JSON.parse(readFileSync(process.argv[3]??new URL('./period-320-certificate.json',import.meta.url)));
  assert.equal(corpus.sample,323);assert.equal(receipt.sample,323);
  const baseline=defectsOfSample(corpus.sample_record);
  const structural=corpus.structural_holes.find(row=>row.projective_direction===32);
  assert.deepEqual(structural,receipt.structural_source);
  const raw=new Map(baseline), A=makeVectorAlgebra();
  raw.set(32,0);raw.set(A.neg[32],0);
  const inside=new Set(structural.span);
  assert.equal(inside.size,9);
  const [a,b,c]=structural.seed;
  const proposed=A.plus[a*A.V+A.plus[b*A.V+c]];
  assert.notEqual(raw.get(A.sub[a*A.V+b]),proposed);
  for(const x of inside)for(const y of inside)if(x!==y){
    const t=raw.get(A.sub[x*A.V+y]);assert.notEqual(t,undefined);
    assert.ok(inside.has(A.sub[t*A.V+A.plus[x*A.V+y]]));
  }
  const decision=verifyStableCertificate(baseline,[32],320,receipt.witness);
  assert.equal(decision.size,28);
  const search=stabilizedSearch(baseline,[32],[320],A);
  assert.equal(search.bare,null);assert.deepEqual(search.witnesses[320],receipt.witness);
  console.log(JSON.stringify({sample:323,direction:320,short_impossible:true,...decision}));
}
