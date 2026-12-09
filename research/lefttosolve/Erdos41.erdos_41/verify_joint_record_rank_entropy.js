"use strict";
function check(){
 const C={families:0,nonlinearFamilies:0,b3Targets:0,tripleWords:0,certificates:0,recordLabels:0,decoderFibres:0,conditionalScores:0,positiveDecoderFibres:0,positiveHits:0,boxBounds:0,nonvacuousBoxBounds:0,positiveNonvacuousBoxBounds:0,paletteBounds:0,rankDeficits:0,nonconstantRankDeficits:0,stageMixtures:0,adaptiveProducts:0,adaptivePositiveProducts:0,sharedNuisanceCases:0,sharedNuisanceHits:0,sharedNuisanceFixedW:0};
 const ok=(b,m)=>{if(!b)throw Error(m)};
 let seed=932823;
 const rand=(n)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a};
 const frac=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);ok(b>0n,"denom");let g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
 const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 const zero=frac(0),one=frac(1);
 const rank=(rows,d)=>{let a=rows.map(v=>v.map(BigInt)),r=0;for(let c=0;c<d;c++){let j=r;while(j<a.length&&a[j][c]===0n)j++;if(j===a.length)continue;[a[r],a[j]]=[a[j],a[r]];for(let i=r+1;i<a.length;i++)if(a[i][c]){let p=a[r][c],q=a[i][c];a[i]=a[i].map((x,k)=>p*x-q*a[r][k]);let g=a[i].reduce((a,b)=>gcd(a,b),0n);if(g>1n)a[i]=a[i].map(x=>x/g)}r++;if(r===a.length)break}return r};
 const independent=(rows,d)=>{let arr=[];for(let i=0;i<rows.length;i++)if(rank([...arr.map(j=>rows[j]),rows[i]],d)>arr.length)arr.push(i);return arr};
 const box=(R,d)=>{let a=[[]];for(let i=0;i<d;i++)a=a.flatMap(x=>Array.from({length:R},(_,j)=>[...x,j]));return a};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 const key=a=>a.join(",");
 const checkB3=(S)=>{let a=[...S].sort((a,b)=>a-b),seen=new Set;for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let v=a[i]+a[j]+a[k];ok(!seen.has(v),"not B3 target");seen.add(v);C.tripleWords++}C.b3Targets++};
 const powerWord=k=>Array.from({length:k},(_,i)=>4**i+1);
 const allPairs=I=>{let e=[];for(let i=0;i<I.length;i++)for(let j=i+1;j<I.length;j++)e.push([[I[i],I[j]],[1,-1]]);return e};
 const rec=(I,mode,rows)=>{let E=[];let inI=new Set(I);
   if(mode===0){for(let i=0;i<rows.length;i+=2)if(inI.has(i)&&inI.has(i+1))E.push([[i,i+1],[1,-1]]);}
   else if(mode===1){for(let i=0;i<rows.length;i+=3)if(inI.has(i)&&inI.has(i+1)&&inI.has(i+2))E.push([[i,i+1,i+2],[1,1,-1]]);}
   else if(mode===3){for(let i=0;i<I.length;i++)for(let j=i+1;j<I.length;j++)if(Math.floor(I[i]/3)===Math.floor(I[j]/3))E.push([[I[i],I[j]],[1,-1]]);}
   else {E=allPairs(I).filter((_,j)=>j%3!==1);for(let i=0;i+2<I.length;i+=2)E.push([[I[i],I[i+1],I[i+2]],i%4===0?[1,1,-1]:[1,1,1]]);if(I.length===1)E.push([[I[0]],[1]]);}
   return E
 };
 function cert(I,E,rows,d){
   let roles=new Map;
   for(const [inds,signs] of E)for(let j=0;j<inds.length;j++){
     let c=signs.filter(s=>s===signs[j]).length;
     roles.set(inds[j],Math.min(roles.get(inds[j])||3,c))
   }
   let covered=[...roles.keys()].sort((a,b)=>a-b);
   let B=rows?independent(covered.map(i=>rows[i]),d).map(i=>covered[i]):covered;
   return {E,B,c:B.reduce((p,i)=>p*BigInt(roles.get(i)),1n)}
 }
 function analyse(words,weights,S,I,E,rows,R,d){
   const {B,c}=cert(I,E,rows,d);let labels=new Map, keys=[],hits=[];
   let hitCount=0;const weightTotal=weights.reduce((a,b)=>a+b,0n);
   for(let z=0;z<words.length;z++){
     let w=words[z],lv=key(E.map(([is,ss])=>is.reduce((a,i,j)=>a+ss[j]*w[i],0))),bv=key(B.map(i=>w[i]));
     keys.push([lv,bv]);let values=I.map(i=>w[i]),hit=new Set(values).size===values.length&&values.every(x=>S.has(x));hits.push(hit);if(hit)hitCount++;
     if(!labels.has(lv))labels.set(lv,{w:0n,b:new Map});let l=labels.get(lv);l.w+=weights[z];
     if(!l.b.has(bv))l.b.set(bv,{w:0n,h:0n});let b=l.b.get(bv);b.w+=weights[z];if(hit)b.h+=weights[z];
   }
   C.certificates++;C.recordLabels+=E.length;C.positiveHits+=hitCount;
   for(const l of labels.values()){
     let h=0n,s=zero;for(const b of l.b.values())if(b.h){h++;s=add(s,frac(b.h,c*b.w));}
     ok(h<=c,"joint decoder");ok(le(s,one),"conditional score");
     C.decoderFibres++;C.conditionalScores++;if(h)C.positiveDecoderFibres++;
   }
   if(rows){
     let M=BigInt(labels.size),r=B.length;
     let lim=c*M*BigInt(R)**BigInt(d-r);
     ok(BigInt(hitCount)<=lim,"box count");C.boxBounds++;
     if(lim<BigInt(words.length)){C.nonvacuousBoxBounds++;if(hitCount)C.positiveNonvacuousBoxBounds++}
     let W=E.map(([is,ss])=>Array.from({length:d},(_,j)=>is.reduce((a,i,l)=>a+ss[l]*rows[i][j],0)));
     let basis=independent(W,d);let t=basis.length;
     let lim2=basis.reduce((a,i)=>a*BigInt(1+(R-1)*W[i].reduce((s,x)=>s+Math.abs(x),0)),1n);
     ok(M<=lim2,"joint label palette");ok(t<=r,"label rank");C.paletteBounds++;
     if(r>t){C.rankDeficits++;if(M>1n)C.nonconstantRankDeficits++}
   }
   const scores=keys.map(([l,b],z)=>hits[z]?frac(labels.get(l).w,c*labels.get(l).b.get(b).w):zero);
   const expected=scores.reduce((s,q,z)=>add(s,mul(frac(weights[z],weightTotal),q)),zero);
   ok(le(expected,one),"unconditional score");
   return scores
 }
 function stage(words,weights,S,mode,rows,R,d){
   let k=words[0].length,den=2**k,mix=words.map(()=>zero);
   for(let mask=0;mask<den;mask++){
     let I=Array.from({length:k},(_,i)=>i).filter(i=>mask&(1<<i));
     let E=rec(I,mode,rows||words[0]);let q=analyse(words,weights,S,I,E,rows,R,d);
     for(let z=0;z<words.length;z++)mix[z]=add(mix[z],mul(frac(1,den),q[z]));
   }
   const W=weights.reduce((a,b)=>a+b,0n);
   let E=mix.reduce((s,q,z)=>add(s,mul(frac(weights[z],W),q)),zero);ok(le(E,one),"stage mixture");C.stageMixtures++;
   return {mix,E}
 }
 for(let iter=0;iter<64;iter++){
   let mode=iter%4,R=2+rand(3),d=mode===3?3:2+rand(2),k=6;
   let rows=Array.from({length:k},()=>Array.from({length:d},()=>rand(5)-2));
   if(mode===0){for(let i=0;i<k;i+=2)rows[i+1]=[...rows[i]];}
   if(mode===1){for(let i=0;i<k;i+=3)rows[i+2]=rows[i].map((x,j)=>x+rows[i+1][j]);}
   if(mode===3){rows=Array.from({length:k},(_,i)=>[+(i<3),+(i>=3),i%3]);}
   let params=box(R,d),p=params[rand(params.length)],plant=powerWord(k),u=plant.map((x,i)=>x-dot(rows[i],p));
   let words=params.map(z=>rows.map((v,i)=>u[i]+dot(v,z))),weights=params.map(()=>BigInt(1+rand(17)));
   let S=new Set(plant);checkB3(S);stage(words,weights,S,mode,rows,R,d);C.families++;
   let subset=new Set(plant.filter((_,i)=>i%3!==iter%3));checkB3(subset);stage(words,weights,subset,mode,rows,R,d)
 }
 for(let iter=0;iter<32;iter++){
   let plant=powerWord(5),S=new Set(plant);checkB3(S);
   let words=Array.from({length:7},(_,i)=>i===0?plant:plant.map((x,j)=>rand(4)===0?x+rand(4):plant[rand(5)]));
   let weights=words.map(()=>BigInt(1+rand(13)));
   stage(words,weights,S,2,null,0,0);C.nonlinearFamilies++
 }
 for(let it=0;it<20;it++){
   let S=new Set(powerWord(5));checkB3(S);
   let words=[[1,5,17],[5,17,65],[1,1,2]],weights=[1n,2n,BigInt(1+it%5)];
   let s1=stage(words,weights,S,2,null,0,0),tot=zero,W=weights.reduce((a,b)=>a+b,0n);
   for(let i=0;i<words.length;i++){
     let ws=[[17,65,257],[1,5,17],[words[i][0],words[i][1],65]],wt=[BigInt(i+1),BigInt(1+it%3),3n];
     let s2=stage(ws,wt,S,2,null,0,0),V=wt.reduce((a,b)=>a+b,0n);
     for(let j=0;j<ws.length;j++){let q=mul(s1.mix[i],s2.mix[j]);tot=add(tot,mul(q,mul(frac(weights[i],W),frac(wt[j],V))));C.adaptiveProducts++;if(q[0])C.adaptivePositiveProducts++}
   }
   ok(le(tot,one),"adaptive product expectation")
 }
 // One long latent word, labels genuinely varying in common nuisance w.
 for(let it=0;it<24;it++){
   let g=3+(it%2),d=g+1,R=3,L=3,k=g*L;
   let rows=Array.from({length:k},(_,i)=>Array.from({length:d},(_,j)=>j===d-1?i%L:+(j===Math.floor(i/L))));
   let P=box(R,d),p=P[rand(P.length)],plant=powerWord(k),u=plant.map((x,i)=>x-dot(rows[i],p));
   let words=P.map(z=>rows.map((v,i)=>u[i]+dot(v,z))),weights=P.map(()=>BigInt(1+rand(11)));let S=new Set(plant);checkB3(S);
   for(let mask=1;mask<(1<<g);mask++){
     let I=[];for(let j=0;j<g;j++)if(mask&(1<<j)){I.push(3*j,3*j+1);if(rand(2))I.push(3*j+2)}else if(rand(2))I.push(3*j+2);
     let E=[];let h=0;for(let j=0;j<g;j++){let J=I.filter(i=>Math.floor(i/3)===j);if(J.length>=2){h++;E.push([[J[0],J[1]],[1,-1]])}}
     analyse(words,weights,S,I,E,rows,R,d);
     let count=0,byW=Array(R).fill(0);
     for(let z=0;z<P.length;z++){let x=I.map(i=>words[z][i]);if(new Set(x).size===x.length&&x.every(v=>S.has(v))){count++;byW[P[z][d-1]]++}}
     ok(count<=R**(d-h),"shared nuisance total");for(const v of byW){ok(v<=R**(g-h),"shared nuisance fixed w");C.sharedNuisanceFixedW++}
     C.sharedNuisanceCases++;C.sharedNuisanceHits+=count;
   }
 }
 ok(C.positiveNonvacuousBoxBounds>0&&C.nonconstantRankDeficits>0&&C.sharedNuisanceHits>0,"vacuous regression");
 return C
}
if (typeof console !== 'undefined') console.log(JSON.stringify(check(), null, 2));
