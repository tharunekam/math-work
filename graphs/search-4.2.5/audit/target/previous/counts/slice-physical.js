module.exports=function slicePhysical(I,z,F,E,wrap,q){
'use strict';
const n=47,L=36,base=I.mod(z.main).open(z.raw),core=base.model(z.p).core,K=core.eng.assemble(n,core.A,core.d),R=K.runtime({sources:K.std,data:K.data}),ca=R.get('energy-costs-capacity').pricesForVariance(n,L);
const path=F['theory/assignment-path.js'],pc=I.mod(E['pc/physical.js']),graph=pc.restricted(path,n,L,q.prefix),G=I.mod(F['theory/global-moments.js']),N=I.mod(E['lower/global-second.js']),S=I.mod(F['theory/row-moments.js']),m=wrap.wrapper(graph,n,L,ca.w2,ca.w3,...q.variance,{factors:q.factors||[.25,.5,1,2]});
const c=z.nat.scale.map(BigInt),args=[n,L,c,m,q.lo,q.hi,q.D],global=G.globalMoments(...args),negative=N.energyMoments(...args).negative2,rows=q.rows?Array.from({length:Math.ceil(n/2)},(_,i)=>{const d=S.rowMoments(...args,i);return [-d.negative2.upper,d.a2.upper];}):null;
return {physical:{n,L,prefix:q.prefix,D:q.D,lo:q.lo,hi:q.hi,global,globalLower2:-negative.upper,lowerRecord:negative,rows},count:m.summary.length,improved:m.summary.filter(([a,b])=>BigInt(a)>BigInt(b)).length,summary:m.summary};
};