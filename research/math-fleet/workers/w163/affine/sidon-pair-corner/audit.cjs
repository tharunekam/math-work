"use strict";
function audit(){
  function ok(b,msg){if(!b)throw Error(msg)}
  function rank(rows){const B=new Map();for(let r of rows){while(r){const k=r.toString(2).length-1;if(B.has(k))r^=B.get(k);else{B.set(k,r);break}}}return B.size}
  let seed=0x6d7a183b;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;seed>>>=0;return seed%n}
  function shuffle(a){a=a.slice();for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
  const bit=i=>1n<<BigInt(i),counts={cases:0,apnPairs:0,nonlinearAPNPairs:0,simplexPairs:0,randomSidonPairs:0,sharedDirections:0,commonPlaneRows:0,cornerRows:0,overlapFibers:0,largeFibers:0,singletonFibers:0,rankFormula:0,fullTetrahedronChecks:0,fullShapes:0,orderChecks:0,localCliqueChecks:0,scalarSharpness:0};
  function dirs(A){const D=new Map();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){let a=A[i]^A[j];if(D.has(a))return null;D.set(a,[i,j])}return D}
  function test(B,C,kind,scalar=false){
    let b=B.length,c=C.length,DB=dirs(B),DC=dirs(C);ok(DB&&DC,"not Sidon");
    const J=[...DB.keys()].filter(a=>DC.has(a)),index=new Map(J.map((a,i)=>[a,i])),R=[],M=[],I=[],F=new Map();
    for(let i=0;i<b;i++)for(let j=0;j<c;j++){let s=B[i]^C[j];if(!F.has(s))F.set(s,[]);F.get(s).push([i,j])}
    for(const a of J){let [i,k]=DB.get(a),[j,l]=DC.get(a);R.push(bit(i*c+j)^bit(i*c+l)^bit(k*c+j)^bit(k*c+l));M.push(bit(i)^bit(k)^bit(b+j)^bit(b+l))}
    for(let i=0;i<b;i++)for(let j=i+1;j<b;j++)for(let k=j+1;k<b;k++){
      let A=[B[i]^B[j],B[i]^B[k],B[j]^B[k]];if(!A.every(a=>index.has(a)))continue;
      let m=0n;for(const a of A)for(const u of DC.get(a))m^=bit(u);
      if(m===0n)I.push(A.reduce((z,a)=>z^bit(index.get(a)),0n));
    }
    const S=b*c-F.size,r=rank(R),m=rank(M),ri=rank(I),delta=J.length-m-ri;
    ok(ri===J.length-S+r,"corner formula");ok(delta===S-r-m&&delta>=0,"delta formula");ok(4*(S-r)<=b*c,"quadratic bound");
    let singleton=0,large=0,ln=0n,ld=1n,twice=0;
    function add(a,b){ln=ln*BigInt(b)+BigInt(a)*ld;ld*=BigInt(b);let x=ln,y=ld;while(y){let z=x%y;x=y;y=z}if(x){ln/=x;ld/=x}}
    for(const X of F.values()){let n=X.length;twice+=n*(n-1)/2;if(n===1)singleton++;if(n>=5){large+=n;counts.largeFibers++}if(n===2)add(1,2);else if(n>=3){add(3,4);for(let j=4;j<=n;j++)add(1,j)}counts.overlapFibers++}
    ok(twice===2*J.length,"two translations");ok(BigInt(S-r)*ld<=ln,"harmonic bound");ok(100*(S-r)<=25*b*c-25*singleton-large,"stability");
    counts.singletonFibers+=singleton;counts.sharedDirections+=J.length;counts.commonPlaneRows+=I.length;counts.cornerRows+=R.length;counts.rankFormula++;counts.cases++;counts[kind]++;
    if(scalar){ok(b===c&&S-r===b*(b-2)/4,"scalar sharpness");counts.scalarSharpness++}
    for(let rep=0;rep<3;rep++){
      const order=shuffle([...F.keys()]),pos=new Map(order.map((s,i)=>[s,i]));let lb=0;
      for(const [s,X] of F){let rows=[];for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){let t=s^B[X[i][0]]^B[X[j][0]];ok(F.has(t),"second overlap absent");if(pos.get(s)<pos.get(t))rows.push(bit(i)^bit(j))}
        const local=rank(rows);lb+=local;let forest=0;
        if(X.length>=3){let first=[];for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){let t=s^B[X[i][0]]^B[X[j][0]];if(pos.get(s)<pos.get(t))first.push(bit(i)^bit(j))}forest=rank(first)}
        else forest=local;
        for(let j=3;j<X.length;j++){let has=false;for(let i=0;i<j;i++){let t=s^B[X[i][0]]^B[X[j][0]];if(pos.get(s)<pos.get(t))has=true}if(has)forest++}
        ok(local>=forest,"clique rank bound");counts.localCliqueChecks++;
      }
      ok(r>=lb,"block triangular rank bound");counts.orderChecks++;
    }
    if(b+c<=14){
      let big=1;while(big<=Math.max(...B,...C))big*=2;const A=B.concat(C.map(x=>x^big)),P=new Map(),D=new Map(),W=[];
      function plane(a,b,c){const v=[a^b,a^c,b^c].sort((a,b)=>a-b),key=v.join(",");if(!P.has(key)){for(const x of v)if(!D.has(x))D.set(x,D.size);P.set(key,{id:P.size,v})}return bit(P.get(key).id)}
      for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++)plane(A[i],A[j],A[k]);
      for(let i=1;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(let k=j+1;k<A.length;k++){W.push(plane(A[0],A[i],A[j])^plane(A[0],A[i],A[k])^plane(A[0],A[j],A[k])^plane(A[i],A[j],A[k]));counts.fullTetrahedronChecks++}
      const DD=[...P.values()].map(z=>z.v.reduce((s,x)=>s^bit(D.get(x)),0n));ok(P.size-rank(DD)-rank(W)===delta,"full split tetrahedron rank");counts.fullShapes++;
    }
  }
  const polys={2:7,3:11,4:19,5:37,6:67};
  for(let d=2;d<=6;d++){
    const q=2**d,p=polys[d];function mul(a,b){let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&q)a^=p}return z}
    const cube=x=>mul(mul(x,x),x),B=Array.from({length:q},(_,x)=>x+q*cube(x));
    for(let lam=1;lam<q;lam++){if(d===6&&lam>8)break;const C=Array.from({length:q},(_,x)=>x+q*(cube(x)^mul(lam,x)));test(B,C,"apnPairs",true)}
    for(let i=0;i<(d<5?28:10);i++){
      // Apply a random invertible output-linear transformation and an independent additive shear.
      let basis=Array.from({length:d},(_,i)=>1<<i);for(let j=0;j<4*d;j++){let a=rnd(d),b=rnd(d);if(a!==b)basis[a]^=basis[b]}
      let L=Array.from({length:d},()=>rnd(q));
      function lin(x,A){let y=0;for(let j=0;j<d;j++)if(x&(1<<j))y^=A[j];return y}
      const C=Array.from({length:q},(_,x)=>x+q*(lin(cube(x),basis)^lin(x,L)));
      const diff=Array.from({length:q},(_,x)=>(B[x]^C[x])>>d);let nonlinear=false;for(let x=0;x<q;x++)for(let y=0;y<q;y++)if(diff[x^y]!== (diff[x]^diff[y]))nonlinear=true;
      test(B,C,"apnPairs");if(nonlinear)counts.nonlinearAPNPairs++;
      if(d<=5){const b=2+rnd(q-1),c=2+rnd(q-1);test(shuffle(B).slice(0,b),shuffle(C).slice(0,c),"apnPairs")}
    }
  }
  function greedy(n,max){let A=[];for(const x of shuffle(Array.from({length:max},(_,i)=>i))){if(dirs(A.concat(x))){A.push(x);if(A.length===n)break}}return A}
  for(let i=0;i<250;i++){let max=2**(4+rnd(4));let B=greedy(2+rnd(8),max),C=greedy(2+rnd(8),max);test(B,C,"randomSidonPairs")}
  for(let i=0;i<80;i++){const A=[0,1,2,4,8,16,32,64],B=shuffle(A).slice(0,2+rnd(7));let basis=[1,2,4,8,16,32,64];for(let j=0;j<25;j++){let a=rnd(7),b=rnd(7);if(a!==b)basis[a]^=basis[b]}const C=shuffle([0,...basis]).slice(0,2+rnd(7));test(B,C,"simplexPairs")}
  return counts;
}
console.log(JSON.stringify(audit()));
