"use strict";
function audit(){
  function ok(b,msg){if(!b)throw Error(msg)}
  function rank(rows){const B=new Map();for(let r of rows){while(r){const k=r.toString(2).length-1;if(B.has(k))r^=B.get(k);else{B.set(k,r);break}}}return B.size}
  const bit=i=>1n<<BigInt(i);let seed=0xc163d2;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n}
  function shuffle(a){a=a.slice();for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
  const counts={cases:0,repeatedDirectionPairs:0,nonSidonPairs:0,strictComparisonRanks:0,marginalRankChecks:0,marginalRows:0,positiveKappa:0,positiveGluing:0,commonPlanes:0,occurrences:0,rectangleRows:0,comparisonRows:0,overlaps:0,fullTetrahedronRows:0,orderChecks:0,globalBounds:0,structured:0};
  function test(B,C,structured=false){
    const b=B.length,c=C.length,F=new Map(),first=new Map(),occCount=new Map(),R=[],R0=[],P=new Map(),D=new Map();
    for(let i=0;i<b;i++)for(let j=0;j<c;j++){let s=B[i]^C[j];if(!F.has(s))F.set(s,[]);F.get(s).push([i,j])}
    function multiplicities(A){const m=new Map();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){let a=A[i]^A[j];m.set(a,(m.get(a)||0)+1)}return m}
    const MB=multiplicities(B),MC=multiplicities(C),J=[...MB.keys()].filter(x=>MC.has(x)),JI=new Map(J.map((a,i)=>[a,i]));
    if([...MB.values(),...MC.values()].some(x=>x>1))counts.nonSidonPairs++;
    if(J.some(a=>MB.get(a)*MC.get(a)>1))counts.repeatedDirectionPairs++;
    for(const [s,X] of F){for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
      let [u,v]=X[i],[u2,v2]=X[j],a=B[u]^B[u2],y=bit(u*c+v)^bit(u2*c+v2);
      occCount.set(a,(occCount.get(a)||0)+1);if(first.has(a))R.push(y^first.get(a));else first.set(a,y);
      let t=s^a;ok(F.has(t),"other alignment absent");if(s<t)R0.push(y^bit(u*c+v2)^bit(u2*c+v));
    }}
    for(const a of J)ok(occCount.get(a)===2*MB.get(a)*MC.get(a),"multiplicity formula");
    ok(first.size===J.length,"shared direction count");const S=b*c-F.size,rr=rank(R),rr0=rank(R0);
    ok(rr>=rr0&&rr<=S,"comparison ranks");if(rr>rr0)counts.strictComparisonRanks++;
    // Marginal maps kill all rectangles. Compare their rank to the two parallel-pair spaces.
    function marg(v){let z=0n;for(let i=0;i<b;i++)for(let j=0;j<c;j++)if(v&bit(i*c+j))z^=bit(i)^bit(b+j);return z}
    const lr=rank(R.map(marg));ok(R0.every(v=>marg(v)===0n),"rectangle marginal");
    function parallel(A,offset){let refs=new Map(),rows=[];for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){let d=A[i]^A[j];if(!JI.has(d))continue;let z=bit(offset+i)^bit(offset+j);if(refs.has(d))rows.push(z^refs.get(d));else refs.set(d,z)}return rows}
    let LB=parallel(B,0),LC=parallel(C,b),lb=rank(LB),lc=rank(LC);
    ok(lr===lb+lc&&rr-rr0>=lr,"marginal rank lower bound");
    ok((rr===rr0)===J.every(a=>MB.get(a)===1&&MC.get(a)===1),"exact strictness criterion");
    counts.marginalRankChecks++;counts.marginalRows+=LB.length+LC.length;
    let singleton=0,large=0,num=0n,den=1n;function add(a,b){num=num*BigInt(b)+BigInt(a)*den;den*=BigInt(b);let x=num,y=den;while(y){let z=x%y;x=y;y=z}if(x){num/=x;den/=x}}
    for(const X of F.values()){let m=X.length;if(m===1)singleton++;if(m>=5)large+=m;if(m===2)add(1,2);else if(m>=3){add(3,4);for(let i=4;i<=m;i++)add(1,i)}}
    ok(BigInt(S-rr0)*den<=num,"harmonic bound");ok(100*(S-rr)<=25*b*c-25*singleton-large,"stability");
    function plane(a,b,c){const v=[a^b,a^c,b^c].sort((a,b)=>a-b),key=v.join(",");if(!P.has(key)){for(const x of v)if(!D.has(x))D.set(x,D.size);P.set(key,{id:P.size,v})}return P.get(key).id}
    function shape(A){let ids=new Set(),W=[];for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)ids.add(plane(A[i],A[j],A[k]));
      for(let i=1;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++){W.push(bit(plane(A[0],A[i],A[j]))^bit(plane(A[0],A[i],A[k]))^bit(plane(A[0],A[j],A[k]))^bit(plane(A[i],A[j],A[k])));counts.fullTetrahedronRows++}return {ids,W}
    }
    const B0=shape(B),C0=shape(C);let high=1;while(high<=Math.max(...B,...C))high*=2;const A0=shape(B.concat(C.map(x=>x^high)));
    const pp=[...P.values()],toD=ids=>[...ids].map(i=>pp[i].v.reduce((s,x)=>s^bit(D.get(x)),0n)),DB=toD(B0.ids),DC=toD(C0.ids),DA=toD(A0.ids);
    const I=[...B0.ids].filter(i=>C0.ids.has(i)),DI=I.map(i=>pp[i].v.reduce((s,x)=>s^bit(JI.get(x)),0n));
    const dI=rank(DI),dInter=rank(DB)+rank(DC)-rank(DB.concat(DC)),wInter=rank(B0.W)+rank(C0.W)-rank(B0.W.concat(C0.W)),kappa=I.length-dI-wInter;
    const dB=B0.ids.size-rank(DB)-rank(B0.W),dC=C0.ids.size-rank(DC)-rank(C0.W),dA=A0.ids.size-rank(DA)-rank(A0.W);
    ok(dI===J.length-S+rr,"exact common plane rank");
    ok(kappa>=0&&dInter<=J.length,"intersection dimensions");
    ok(dA===dB+dC+S-rr-(J.length-dInter)-kappa,"exact defect recursion");
    ok(4*(dA-dB-dC)<=b*c,"gluing bound");ok(8*dA<=(b+c)*(b+c-1),"global bound");
    counts.globalBounds++;if(kappa>0)counts.positiveKappa++;if(dA>dB+dC)counts.positiveGluing++;
    counts.commonPlanes+=I.length;counts.occurrences+=[...occCount.values()].reduce((a,b)=>a+b,0);counts.rectangleRows+=R0.length;counts.comparisonRows+=R.length;counts.overlaps+=F.size;
    for(let i=0;i<2;i++){let order=shuffle([...F.keys()]),pos=new Map(order.map((s,i)=>[s,i])),sum=0;for(const [s,X] of F){let rows=[];for(let j=0;j<X.length;j++)for(let k=j+1;k<X.length;k++){let t=s^B[X[j][0]]^B[X[k][0]];if(pos.get(s)<pos.get(t))rows.push(bit(j)^bit(k))}sum+=rank(rows)}ok(rr0>=sum,"block order");counts.orderChecks++}
    counts.cases++;if(structured)counts.structured++;
  }
  for(let m=1;m<16;m++)for(let n=1;n<16;n++)test(Array.from({length:4},(_,i)=>i).filter(i=>m&(1<<i)),Array.from({length:4},(_,i)=>i).filter(i=>n&(1<<i)));
  for(let i=0;i<1100;i++){let q=2**(3+rnd(3)),all=Array.from({length:q},(_,i)=>i);let B=shuffle(all).slice(0,1+rnd(Math.min(9,q))),C=shuffle(all).slice(0,1+rnd(Math.min(9,q)));test(B,C)}
  for(let i=0;i<120;i++){let q=4+rnd(3),H=[0,1,2,3],B=[],C=[];for(let k=0;k<q;k++){if(rnd(2))for(const h of H)B.push(4*k+h);else B.push(4*k+rnd(4));if(rnd(2))for(const h of H)C.push(4*k+h);else C.push(4*k+rnd(4))}B=shuffle(B).slice(0,12);C=shuffle(C).slice(0,12);test(B,C,true)}
  return counts;
}
console.log(JSON.stringify(audit()));
