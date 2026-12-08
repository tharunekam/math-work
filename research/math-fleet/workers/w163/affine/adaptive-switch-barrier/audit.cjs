function audit(){
 let seed=0x4d1a2c3b;
 function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 function ok(b,s){if(!b)throw Error(s)}
 function C(n,k){if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)/i;return Math.round(r)}
 function* comb(xs,k,i=0,p=[]){if(k===0){yield p;return}for(let j=i;j<=xs.length-k;j++)yield*comb(xs,k-1,j+1,p.concat(xs[j]))}
 function take(xs,k){let a=xs.slice();for(let i=0;i<k;i++){let j=i+rnd()%(a.length-i);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,k).sort((a,b)=>a-b)}
 function gf(a,b,m,poly){let v=0;while(b){if(b&1)v^=a;b>>>=1;a<<=1;if(a&(1<<m))a^=poly}return v}
 function gold(m,poly,e){return Array.from({length:1<<m},(_,x)=>{let z=1;for(let j=0;j<e;j++)z=gf(z,x,m,poly);return x|(z<<m)})}
 function greedy(n,m){let a=[],d=new Map;for(let t=0;t<4000&&a.length<n;t++){let v=rnd()%(1<<m);if(a.includes(v)||a.some(x=>(d.get(x^v)||0)>=2))continue;for(let x of a)d.set(x^v,(d.get(x^v)||0)+1);a.push(v)}return a.sort((a,b)=>a-b)}
 function key(t){let [a,b,c]=t;let d=[a^b,a^c,b^c].sort((a,b)=>a-b);return d[0]+":"+d[1]}
 function edge(a,b){return Math.min(a,b)+":"+Math.max(a,b)}
 function lab(S,label){let m=new Map;for(let t of comb(S,3)){let k=label(t);if(!m.has(k))m.set(k,[]);m.get(k).push(t)}return m}
 let z={affineSets:0,affinePlaneClasses:0,flats:0,affinePairs:0,intersectionTwoShared:0,distinctTriangleCollisions:0,jointCylinderChecks:0,assignmentChecks:0,conflictingCylinders:0,arbitraryPartitions:0,goodSetChecks:0,partitionPairChecks:0,witnessTailChecks:0,witnessNeighborhoods:0,polynomialIdentities:0,nontrivialOverlap:0};
 function checkAffine(X){
  let n=X.length,d=new Map,edgeFlat=new Map,flats=[];
  z.affineSets++;
  for(let [a,b] of comb(X,2))d.set(a^b,(d.get(a^b)||0)+1);
  ok([...d.values()].every(x=>x<=2),"direction multiplicity");
  for(let [id,ts] of lab(X,key)){
   z.affinePlaneClasses++;ok(ts.length===1||ts.length===4,"plane class");
   if(ts.length===4){let f=[...new Set(ts.flat())];ok(f.length===4&&f.reduce((a,b)=>a^b,0)===0,"flat");flats.push(f);for(let [a,b] of comb(f,2)){let e=edge(a,b);ok(!edgeFlat.has(e),"edge-disjoint");edgeFlat.set(e,id)}}
  }
  z.flats+=flats.length;ok(6*flats.length<=C(n,2),"flat budget");
  let kmax=Math.max(3,Math.min(8,Math.floor(n/2)));
  for(let t=0;t<(n>24?1800:500);t++){
   let k=3+rnd()%(kmax-2),S=take(X,k),j=rnd()%(k+1),outside=X.filter(x=>!S.includes(x));if(k-j>outside.length)continue;
   let T=take(S,j).concat(take(outside,k-j)).sort((a,b)=>a-b);
   let A=lab(S,key),B=lab(T,key);
   for(let [V,L] of [[S,A],[T,B]]){let q=flats.filter(f=>f.every(x=>V.includes(x))).length;ok(L.size===C(k,3)-3*q,"distinct label count")}
   if(A.size!==C(k,3)||B.size!==C(k,3))continue;
   let h=0,same=0,diff=0,used=new Set;
   for(let [id,[a]] of A){if(!B.has(id))continue;h++;let b=B.get(id)[0],common=a.filter(x=>b.includes(x));
    if(common.length===3)same++;
    else {ok(common.length===2,"common pair");let e=edge(...common);ok(edgeFlat.get(e)===id&&!used.has(e),"unique flat edge");used.add(e);diff++}
   }
   ok(same<=C(j,3)&&diff<=C(j,2)&&h<=C(j,3)+C(j,2),"overlap bound");
   z.affinePairs++;z.distinctTriangleCollisions+=diff;if(j===2&&h)z.intersectionTwoShared++;
   if(A.size+B.size<=8){
    let u=[...new Set([...A.keys(),...B.keys()])],sw=new Map,ar=new Map,br=new Map,bColor=rnd()&1;
    for(let [a,b] of comb(X,2))sw.set(edge(a,b),rnd()&1);
    function off([a,b,c]){return sw.get(edge(a,b))^sw.get(edge(a,c))^sw.get(edge(b,c))}
    for(let [id,[a]] of A)ar.set(id,off(a));for(let [id,[b]] of B)br.set(id,off(b)^bColor);
    let conflict=[...ar].some(([id,v])=>br.has(id)&&br.get(id)!==v),hits=0;
    for(let x=0;x<(1<<u.length);x++){let good=true;for(let i=0;i<u.length;i++){let id=u[i],v=(x>>i)&1;if((ar.has(id)&&ar.get(id)!==v)||(br.has(id)&&br.get(id)!==v)){good=false;break}}if(good)hits++}
    ok(hits===(conflict?0:1),"exact joint assignment");z.jointCylinderChecks++;z.assignmentChecks+=1<<u.length;if(conflict)z.conflictingCylinders++;
   }
  }
 }
 checkAffine(gold(2,7,5));checkAffine(gold(4,19,5));checkAffine(gold(6,67,5));checkAffine(gold(3,11,3));checkAffine(gold(5,37,3));
 for(let i=0;i<70;i++)checkAffine(greedy(5+rnd()%15,6+rnd()%4));
 // Arbitrary partitions with bounded classes, deliberately not geometric.
 for(let trial=0;trial<65;trial++){
  let n=8+rnd()%8,X=Array.from({length:n},(_,i)=>i),all=[...comb(X,3)],B=1+rnd()%Math.min(8,n);
  let order=take(all.map((_,i)=>i),all.length); // take sorts; explicitly reshuffle
  for(let i=order.length-1;i>0;i--){let j=rnd()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
  let labels=new Map,classes=new Map;
  for(let i=0;i<order.length;i++){let t=all[order[i]],id=Math.floor(i/B);labels.set(t.join(","),id);if(!classes.has(id))classes.set(id,[]);classes.get(id).push(t)}
  let label=t=>labels.get(t.join(",")),k=3+rnd()%Math.min(4,n-2),sets=[...comb(X,k)],goods=sets.filter(S=>lab(S,label).size===C(k,3));
  let bad=sets.length-goods.length,collisionPairs=0;
  for(let ts of classes.values())collisionPairs+=C(ts.length,2);
  ok(bad<=collisionPairs*C(n-4,k-4),"bad set union");z.goodSetChecks+=sets.length;z.arbitraryPartitions++;
  if(!goods.length)continue;
  for(let rep=0;rep<Math.min(5,goods.length);rep++){
   let S=goods[rnd()%goods.length],A=lab(S,label),w=[...A.keys()].flatMap(id=>classes.get(id)),U=new Set(w.flat());
   ok(w.length<=B*C(k,3)&&U.size<=3*B*C(k,3),"witness size");let tails=Array(k+1).fill(0);
   for(let T of sets){
    let V=T.filter(x=>U.has(x)).length,TL=lab(T,label),h=[...A.keys()].filter(id=>TL.has(id)).length;
    if(h){ok(V>=3&&h<=C(V,3),"witness support");for(let v=3;v<=V;v++)tails[v]++;if(V<k)z.nontrivialOverlap++}
    z.partitionPairChecks++;
   }
   for(let v=3;v<=k;v++){
    let upper=w.length*C(U.size-3,v-3)*C(n-v,k-v);
    ok(tails[v]<=upper,"exact witness tail");z.witnessTailChecks++;
   }
   z.witnessNeighborhoods++;
  }
 }
 for(let k=3;k<=300;k++)for(let v=3;v<=k;v++){ok(v*(v-1)*(v-2)===6+(v-3)*(v*v+2),"cubic identity");ok(v*(v-1)*(v-2)<=6+(v-3)*(k*k+2),"cubic upper");z.polynomialIdentities++}
 return z;
}
console.log(JSON.stringify(audit()));
