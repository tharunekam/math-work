'use strict';
const {primitiveZ,diffZ,prodZ,nztrim,gbig,divZ}=require('./six-higher-model-nine-projection.js');
function liftTrace(t){const P=Array(2*(t.length-1)+1).fill(0n);let b=[1n];for(let i=0;i<t.length;i++){for(let j=0;j<b.length;j++)P[t.length-1-i+j]+=t[i]*b[j];b=prodZ(b,[1n,0n,1n]);}const f=primitiveZ(P),a=f.at(-1),d=f.length-1;return {a,f:f.map((v,i)=>i===d?1n:v*a**BigInt(d-1-i))};}
function finiteFieldOfSteps(f,a){
 const d=f.length-1;if(f[d]!==1n)throw Error('monic number algebra');const reduce=p=>{p=p.slice();for(let i=p.length-1;i>=d;i--){const z=p[i];if(z)for(let j=0;j<d;j++)p[i-d+j]-=z*f[j];}p.length=Math.min(d,p.length);return nztrim(p);},mul=(p,q)=>reduce(prodZ(p,q)),add=(p,q)=>diffZ(p,q.map(x=>-x)),scale=(p,c)=>p.map(x=>x*c);
 const inverses=new Map();function inverse(h){const key=h.join();if(inverses.has(key))return inverses.get(key);
 let P=f,Q=h,A=[],B=[1n];while(Q.length){while(P.length>=Q.length){const k=P.length-Q.length,alpha=P.at(-1),beta=Q.at(-1),g=gbig(alpha,beta),shift=Array(k).fill(0n),c=beta/g,e=alpha/g;
 P=diffZ(scale(P,c),[...shift,...scale(Q,e)]);A=reduce(diffZ(scale(A,c),[...shift,...scale(B,e)]));const h=[...P,...A].reduce(gbig,0n);if(h>1n){P=P.map(t=>t/h);A=A.map(t=>t/h);}}
 [P,Q]=[Q,P];[A,B]=[B,A];}
 if(P.length!==1){const factor=primitiveZ(P),error=Error('coefficient factor split');error.factor=factor;throw error;}const chk=mul(A,h);if(chk.length!==1||chk[0]!==P[0])throw Error('invalid inverse multiplier');inverses.set(key,A);return A;}
 function clean(P){P=P.slice();while(P.length&&!P.at(-1).length)P.pop();if(!P.length)return [];if(P.at(-1).length>1){const x=inverse(P.at(-1));P=P.map(q=>mul(q,x));}const g=P.flat().reduce(gbig,0n)*(P.at(-1)[0]>0n?1n:-1n);return g===1n?P:P.map(q=>q.map(t=>t/g));}
 function cast(M){if(!M.length)return [];const d=Math.max(...M.map(q=>q.length-1));return clean(M.map(q=>reduce(q.map((t,i)=>t*a**BigInt(d-i)))));}
 function divrem(P,Q,ret){let quotient=[];while(P.length>=Q.length){const i=P.length-Q.length,A=P.at(-1),B=Q.at(-1)[0];if(ret){quotient=quotient.map(q=>scale(q,B));while(quotient.length<=i)quotient.push([]);quotient[i]=add(quotient[i],A);}
 const R=P.map(q=>scale(q,B));for(let j=0;j<Q.length;j++)R[i+j]=diffZ(R[i+j],mul(A,Q[j]));while(R.length&&!R.at(-1).length)R.pop();P=ret?R:clean(R);}
 if(ret&&P.length)throw Error('inexact number-field quotient');return ret?clean(quotient):clean(P);}
 function gcd(P,Q){while(Q.length){const r=divrem(P,Q,false);[P,Q]=[Q,r];}return clean(P);}const div=(P,Q)=>divrem(P,Q,true),sqfree=P=>P.length<2?P:div(P,gcd(P,clean(P.slice(1).map((p,i)=>scale(p,BigInt(i+1))))));
 return {cast,gcd,div,sqfree,native:M=>clean(M.map(reduce))};}
function modelThreeMasks(Kernel,row,parameterKind="trace"){const p=row.poly.map(BigInt),d=p.length-1,a=p.at(-1),seed=parameterKind==="trace"?liftTrace(p):{a,f:p.map((v,i)=>i===d?1n:v*a**BigInt(d-1-i))},{K,build,records}=Kernel,D=[];for(const h of K.D)D.push(K.rect(h));for(let i=0;i<K.D.length;i++)for(let j=0;j<i;j++)D.push(K.rect(K.sub(K.D[i],K.D[j])));
 const frozen=row.recordIds.map(id=>{const z=build(records[id].word);return {id,r:K.rect(z.r),off:K.rect(z.off),central:K.rect(z.central),forbidden:(z.forbidden||[]).map(t=>K.rect(t)),opts:z.options.map(t=>t.map(v=>K.rect(v)))};});
 function one(f){try{const N=finiteFieldOfSteps(f,seed.a),discs=D.map(N.cast),masks=[];if(discs.some(q=>!q.length))return [{f:f.map(String),masks}];
 for(const row of frozen){const r=N.cast(row.r),extra=[N.cast(row.off),N.cast(row.central),...row.forbidden.map(N.cast)];if(extra.some(q=>!q.length))continue;const opts=row.opts.map(t=>t.map(N.cast)),groups=opts.filter(t=>t.every(q=>q.length));
 if(!r.length&&!groups.length){masks.push({id:row.id,wild:true});continue;}const seeds=r.length?[r]:groups.reduce((a,b)=>a.length<=b.length?a:b),polys=new Map();
 for(const s of seeds){let g=N.sqfree(s);if(g.length<2)continue;for(const q of [...discs,...extra,[[],[1n]]]){const h=N.gcd(g,q);if(h.length>1)g=N.div(g,h);if(g.length<=1)break;}
 for(const q of groups){if(g.length<2)break;let missing=g;for(const t of q){const h=N.gcd(missing,t);if(h.length>1)missing=N.div(missing,h);if(missing.length<2)break;}if(missing.length>1)g=N.div(g,missing);}
 if(g.length>1){const p=g.map(v=>v.map(String));polys.set(JSON.stringify(p),p);}}
 if(polys.size)masks.push({id:row.id,polys:[...polys.values()]});}
 return [{f:f.map(String),masks}];}catch(e){if(!e.factor)throw e;const g=e.factor,h=divZ(f,g);if(!h||g.length<=1||h.length<=1)throw e;return [...one(g),...one(h)];}}
 return {scale:seed.a.toString(),pieces:one(seed.f)};}
function concurrentMasks(full,minRecords=4){const scale=BigInt(full.scale);function turn(f,masks){try{const N=finiteFieldOfSteps(f,scale),parts=[],wild=masks.filter(q=>q.wild).map(q=>q.id);
 for(const row of masks)for(const array of row.polys||[]){let p=N.sqfree(N.native(array.map(q=>q.map(BigInt))));for(let j=0,n=parts.length;j<n&&p.length>1;j++){const part=parts[j],g=N.gcd(part.p,p);if(g.length<2)continue;const a=N.div(part.p,g);if(a.length>1){part.p=a;parts.push({p:g,ids:new Set([...part.ids,row.id])});}else part.ids.add(row.id);p=N.div(p,g);}if(p.length>1)parts.push({p,ids:new Set([row.id])});}
 const atoms=parts.filter(q=>wild.length+q.ids.size>=minRecords).map(q=>({p:q.p.map(v=>v.map(String)),ids:[...wild,...q.ids]}));return [{f:f.map(String),wild,atoms}];}catch(e){if(!e.factor)throw e;const g=e.factor,h=divZ(f,g);if(!h||h.length<2||g.length<2)throw e;return [...turn(g,masks),...turn(h,masks)];}}
 return {scale:full.scale,pieces:full.pieces.flatMap(t=>turn(t.f.map(BigInt),t.masks))};}

module.exports={liftTrace,finiteFieldOfSteps,modelThreeMasks,concurrentMasks};
if(require.main===module){const K=require('./six-higher-model-three-observers.js').modelThreeRecords(require('./high-model-zero/pencil.js').modelZeroPencil),i=Number(process.argv[2]),row=require('./six-higher-model-three-concurrent-steps.json')[i];const masks=modelThreeMasks(K,row);console.log(JSON.stringify({index:i,masks,concurrent:concurrentMasks(masks)}));}
