"use strict";
// Exact deterministic integer regression for TwoBlockTensorNativeCancellation.md.
function regression(){
 const out={rows:0,triples:0,lateLabels:0,properComparisons:0,nativeComparisons:0,nativeProductChecks:0,projectionChecks:0,candidateMatchingChecks:0,tensorCases:0,tensorArity3:0,tensorAtoms:0,tensorPairs:0,positiveProduct:0,positiveCauchyResiduals:0,oldErasureChecks:0,positiveOldErasure:0,plantedEdges:0,plantedRecords:0,reuseRejections:0,sharedEndpointRejections:0,saturationChecks:0,positiveSaturation:0,assignmentLoadChecks:0};
 const ok=(v,m)=>{if(!v)throw Error(m)};
 const key=x=>String(x);
 let seed=27369181;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const cmp=(a,b)=>a<b?-1:a>b?1:0;
 function verifyB3(a){a=[...a].sort(cmp);ok(new Set(a).size===a.length,"distinct sites");let ss=new Set;for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let s=a[i]+a[j]+a[k];ok(!ss.has(s),"B3 collision");ss.add(s);out.triples++}out.rows++;return a}
 function native(a){let s=new Set;for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){let d=a[i]-a[j];ok(!s.has(d),"native duplicate");s.add(d)}return s}
 function labels(X,Y){return X.flatMap(x=>Y.map(y=>({v:x+y,x,y}))).sort((u,v)=>cmp(u.v,v.v))}
 function stats(L,ng){let R=new Map,F=new Map,vals=L.map(x=>x.v);ok(new Set(vals).size===L.length,"pair label");out.lateLabels+=L.length;for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){const a=L[i],b=L[j],d=a.v-b.v;ok(d>0n,"order");let arr=R.get(d)||[];const rec=[a.x,a.y,b.x,b.y];arr.push(rec);R.set(d,arr);if(a.x!==b.x&&a.y!==b.y){ok(!ng.has(d),"native proper");let f=F.get(d)||[];f.push(rec);F.set(d,f);out.properComparisons++}else{ok(ng.has(d),"nonproper nonnative");out.nativeComparisons++}}
 const maxRole=Math.max(new Set(L.map(l=>l.x)).size,new Set(L.map(l=>l.y)).size);
 for(let [d,arr] of R){ok(arr.length<=maxRole,"r cap");const f=F.get(d)||[];ok(ng.has(d)?f.length===0:f.length===arr.length,"classification");for(let i=0;i<4;i++){ok(new Set(f.map(r=>r[i])).size===f.length,"projection");out.projectionChecks+=f.length}let used=new Set, chosen=[];for(let r of f)if(r.every(x=>!used.has(x))){chosen.push(r);r.forEach(x=>used.add(x))}ok(5*chosen.length>=f.length,"matching");out.candidateMatchingChecks++}
 return{L,R,F}}
 function allProductCheck(blocks,ng){for(let d of ng){let r=1,f=1;for(let b of blocks){r*=b.R.get(d)?.length||0;f*=b.F.get(d)?.length||0}ok(r===0&&f===0,"native tensor nonzero");out.nativeProductChecks++}}
 function tensor(T,weights,bs,ng){
 const z=new Map;let K=1n;for(let b of bs)K*=BigInt(b.L.length);let S=weights.reduce((a,b)=>a+b,0n), Q=weights.reduce((a,b)=>a+b*b,0n);
 for(let i=0;i<T.length;i++){let w=weights[i];function rec(j,s){if(j===bs.length){z.set(s,(z.get(s)||0n)+w);return}for(let l of bs[j].L)rec(j+1,s+"|"+key(T[i]+l.v))}if(w)rec(0,"")}
 let norm=0n,total=0n;for(let v of z.values()){norm+=v*v;total+=v}ok(total===K*S,"total");let rhs=K*Q;for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){let d=T[i]-T[j];if(d<0n)d=-d;ok(d!==0n,"duplicate T");let r=1n,f=1n;for(let b of bs){r*=BigInt(b.R.get(d)?.length||0);f*=BigInt(b.F.get(d)?.length||0)}ok(r===f,"product exact");if(ng.has(d))ok(f===0n,"native offset");if(f>0n)out.positiveProduct++;rhs+=2n*weights[i]*weights[j]*f;out.tensorPairs++}
 ok(norm===rhs,"tensor identity");const cap=BigInt(z.size);ok(norm*cap>=K*K*S*S,"Cauchy");if(K*K*S*S>K*Q*cap)out.positiveCauchyResiduals++;out.tensorCases++;if(bs.length===3)out.tensorArity3++;out.tensorAtoms+=z.size
 }
 function oldLabels(P,sign){let T=[];for(let x of P[0])for(let y of P[1])for(let z of P[2])T.push({v:x+BigInt(sign)*y+z,sites:[x,y,z]});ok(new Set(T.map(t=>t.v)).size===T.length,"old label injection");return T}
 function oldErasure(T,w){let q=w.reduce((a,b)=>a+b*b,0n),lhs=0n,degree=Array(T.length).fill(0);for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)if(T[i].sites.some(x=>T[j].sites.includes(x))){degree[i]++;degree[j]++;lhs+=2n*w[i]*w[j];out.oldErasureChecks++}ok(lhs<=BigInt(Math.max(...degree))*q,"erasure");if(lhs>0n)out.positiveOldErasure++}
 // Integer moment-curve B3 donors with no base carries, by Newton identities mod p.
 for(let p of [17,19,23,29,31,37,41,43]){
 let B=BigInt(4*p),a=[];for(let x=0;x<p;x++)a.push(BigInt(x)+B*BigInt(x*x%p)+B*B*BigInt(x*x*x%p));
 a=verifyB3(a);const ng=native(a);let roles=Array.from({length:6},(_,i)=>a.filter((_,j)=>j%6===i));let full=[0,1,2].map(i=>stats(labels(roles[2*i],roles[2*i+1]),ng));allProductCheck(full,ng);for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)allProductCheck([full[i],full[j]],ng);
 for(let c=0;c<9;c++){let bs=[0,1,2].map(i=>{let l=labels(roles[2*i],roles[2*i+1]);let sub=l.filter(()=>rand(3)!==0).slice(0,7);if(!sub.length)sub=[l[0]];return stats(sub,ng)});let T=[...new Set([0n,1n,2n,3n,5n,BigInt(rand(30)),BigInt(rand(90)),...(c%2?[a[1]-a[0]]:[])])];let w=T.map(()=>BigInt(1+rand(4)));tensor(T,w,bs.slice(0,2),ng);if(c%3===0)tensor(T.slice(0,4),w.slice(0,4),bs,ng)}
 }
 // Planted genuine B3 row. Distinct basis coordinates, largest coordinate in y
 // makes y'=x+y-x'-d positive. Offset d is a disjoint old triple difference.
 let exponent=0n;const fresh=()=>29n**(exponent++);let P=Array.from({length:3},()=>Array.from({length:4},fresh));const plus=oldLabels(P,1),minus=oldLabels(P,-1);
 const get=(i,j,k,sgn)=>({v:P[0][i]+BigInt(sgn)*P[1][j]+P[2][k],sites:[P[0][i],P[1][j],P[2][k]]});
 const edge=(s,t,sign,blockpair)=>{if(s.v>t.v)[s,t]=[t,s];ok(!s.sites.some(x=>t.sites.includes(x)),"old edge disjoint");return{s,t,d:t.v-s.v,sign,blockpair}};
 let es=[edge(get(0,0,0,1),get(1,1,1,1),1,[0,1]),edge(get(0,0,0,1),get(2,2,2,1),1,[0,2]),edge(get(0,1,0,-1),get(1,0,1,-1),-1,[0,2]),edge(get(3,0,1,1),get(2,3,0,1),1,[1,2])];
 ok(es[0].d===es[2].d,"cross-sign common offset");
 let roles=Array.from({length:3},()=>[[],[]]);let planted=Array.from({length:3},()=>[]);
 for(let j=0;j<3;j++){const ds=[...new Set(es.filter(e=>e.blockpair.includes(j)).map(e=>e.d))];const sharedX=j===0?fresh():null;for(let d of ds)for(let t=0;t<3;t++){let x=j===0&&t===0?sharedX:fresh(),xp=fresh(),y=fresh(),yp=x+y-xp-d;ok(yp>0n,"positive donor");if(!roles[j][0].includes(x))roles[j][0].push(x);roles[j][0].push(xp);roles[j][1].push(y,yp);planted[j].push({d,rec:[x,y,xp,yp]});out.plantedRecords++}}
 const aa=verifyB3([...P.flat(),...roles.flat(2)]), ng=native(aa);
 let bs=roles.map(r=>stats(labels(...r),ng));for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)allProductCheck([bs[i],bs[j]],ng);allProductCheck(bs,ng);
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){const ds=es.filter(e=>e.blockpair.includes(i)&&e.blockpair.includes(j));for(let e of ds){
 let b1=stats(bs[i].L.filter(l=>planted[i].some(p=>p.d===e.d&&((p.rec[0]===l.x&&p.rec[1]===l.y)||(p.rec[2]===l.x&&p.rec[3]===l.y)))),ng);
 let b2=stats(bs[j].L.filter(l=>planted[j].some(p=>p.d===e.d&&((p.rec[0]===l.x&&p.rec[1]===l.y)||(p.rec[2]===l.x&&p.rec[3]===l.y)))),ng);
 ok(b1.F.get(e.d).length>=3&&b2.F.get(e.d).length>=3,"planted common");
 tensor([e.s.v,e.t.v],[1n,1n],[b1,b2],ng);tensor([e.s.v,e.t.v],[2n,3n],[b1,b2],ng);out.plantedEdges++
 }}
 // A 3-block tensor with positive common offset for the crossed sign pair.
 let d=es[0].d;let restricted=bs.map((b,i)=>stats(b.L.filter(l=>planted[i].some(p=>p.d===d&&((p.rec[0]===l.x&&p.rec[1]===l.y)||(p.rec[2]===l.x&&p.rec[3]===l.y)))),ng));
 tensor([0n,d],[1n,1n],restricted,ng);
 for(let T of [plus,minus])oldErasure(T,T.map(()=>BigInt(1+rand(4))));
 for(let j=0;j<3;j++){let selected=[],loads=new Map;for(let e of es.filter(e=>e.blockpair.includes(j))){let f=[...(bs[j].F.get(e.d)||[])];let first=planted[j].find(p=>p.d===e.d)?.rec;if(first)f.sort((a,b)=>Number(!a.every((v,i)=>v===first[i]))-Number(!b.every((v,i)=>v===first[i])));let cand=[];const used=new Set;for(let r of f)if(r.every(x=>!used.has(x))){cand.push(r);r.forEach(x=>used.add(x))}let found=null;for(let r of cand){if(selected.some(s=>s.r.every((x,i)=>x===r[i]))){out.reuseRejections++;continue}if(selected.some(s=>s.e.sign===e.sign&&[s.e.s.v,s.e.t.v].some(v=>v===e.s.v||v===e.t.v)&&s.r.some(x=>r.includes(x)))){out.sharedEndpointRejections++;continue}found=r;break}ok(found!==null,"late assignment");for(let x of found)loads.set(x,(loads.get(x)||0)+1);selected.push({e,r:found});}
 for(let [x,l]of loads){ok(l<=selected.length,"load");out.assignmentLoadChecks++}}
 // Saturated offsets impose at most two neighbours per offset on any label set.
 for(let n=5;n<40;n++){let T=Array.from({length:n},(_,i)=>i*i+2*i),caps=new Set(T.slice(1,Math.min(n,6)).map(t=>t-T[0]));for(let x of T){let hits=T.filter(y=>y!==x&&caps.has(Math.abs(y-x))).length;ok(hits<=2*caps.size,"saturation degree");out.saturationChecks++;if(hits>0)out.positiveSaturation++}}
 ok(out.positiveProduct>0&&out.positiveCauchyResiduals>0&&out.nativeComparisons>0&&out.positiveOldErasure>0&&out.reuseRejections>0&&out.sharedEndpointRejections>0&&out.positiveSaturation>0,"vacuous regression");return out;
}
console.log(JSON.stringify(regression()));
