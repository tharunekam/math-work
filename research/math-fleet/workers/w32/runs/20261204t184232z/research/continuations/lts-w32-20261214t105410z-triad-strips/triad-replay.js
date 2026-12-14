function replay(input){
 const N=([x,y])=>((2*x-y)**2+3*y*y)/4,sub=([a,b],[c,d])=>[a-c,b-d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],conj=([a,b])=>[a-b,-b],rot=([a,b])=>[-b,a-b],orbit=a=>[a,rot(a),rot(rot(a))],key=a=>a.join(","),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1],rep=a=>orbit(a).sort(cmp)[0],gcd=(a,b)=>b?gcd(b,a%b):a,mod=(x,p)=>(x%p+p)%p,assert=(x,msg)=>{if(!x)throw Error(msg)};
 function quotient(a,b,exact=false){let c=mul(a,conj(b)),d=N(b);if(exact)assert(c.every(x=>x%d===0),"nonintegral quotient");return c.map(x=>exact?x/d:Math.round(x/d))}
 function egcd(a,b){while(N(b)){let c=sub(a,mul(quotient(a,b),b));assert(N(c)<N(b),"Euclidean descent");a=b;b=c}return a}
 function testPair(a,b){let ds=orbit(b).map(c=>N(sub(a,c)));assert(ds.every(x=>x>0),"orbit overlap");
 let g=egcd(a,b),x=quotient(a,g,true),y=quotient(b,g,true),ram=mod(x[0]+x[1]-y[0]-y[1],3)===0?3:1;
 assert(ds.reduce(gcd,0)===ram*N(g),"gcd");let cube=z=>mul(mul(z,z),z);
 assert(ds.reduce((x,y)=>x*y,1)===N(sub(cube(a),cube(b))),"product");
 let s=ds.reduce((x,y)=>x+y,0),r=N(a),t=N(b);assert(s===3*(r+t),"sum");
 assert(3*ds.reduce((v,d)=>v+d*d,0)-s*s===18*r*t,"variance");
 assert(ds.every(d=>mod(d-ds[0],3)===0),"mod3");return {ds,ram,g:N(g)}
 }
 let rows=[],count=0,edges=0,pc=0,ram=0,common=0,zero=0,same=0,opp=0,hist=[0,0,0,0],doubleHits=0,distinct=0,radialLock=0;
 for(let r of input.rows){let {A,B,ps,qs,roots,sets,n,P,palette}=r,aa=[...new Map(A.map(a=>[key(rep(a)),rep(a)])).values()],bb=[...new Map(B.map(a=>[key(rep(a)),rep(a)])).values()];
 assert(A.length===n&&B.length===n&&new Set(A.concat(B).map(key)).size===2*n,"sizes");assert(aa.length*3===n&&bb.length*3===n,"orbit sizes");
 let d=new Map;for(let b of B)for(let a of A){let L=N(sub(b,a));d.set(L,(d.get(L)||0)+1);edges++}let labels=[...d.keys()].sort((a,b)=>a-b);
 assert(JSON.stringify(labels)===JSON.stringify(palette)&&labels.length===r.K&&labels.reduce(gcd,0)===1,"palette");
 assert(Math.max(...A.concat(B).map(N))===r.actualR2&&r.actualR2<=r.radiusCap2&&r.actualR2<P,"radius");
 let maps=ps.map((p,i)=>{let [S,T]=sets[i].map(x=>new Set(x));assert(S.size===qs[i]&&T.size===qs[i]&&!S.has(0)&&!T.has(0),"width");let [u,v]=roots[i];assert(mod(u*u+u+1,p)===0&&mod(v*v+v+1,p)===0&&u!==v,"roots");for(let a of A.concat(B)){let x=mod(a[0]+u*a[1],p),y=mod(a[0]+v*a[1],p);assert(S.has(x)!==T.has(y),"eligibility")};assert(labels.some(L=>L%p===0),"active prime");return {p,u,v,S,T}});
 let localHist=[0,0,0,0],pairs=0,pinFingerprints=new Map;
 for(let a of aa)for(let b of bb){let {ds,ram:rr,g}=testPair(a,b);count++;pairs++;if(rr===3)ram++;if(g>1)common++;let D=[...new Set(ds)].sort((a,b)=>a-b),k=key(a)+":"+D.join(",");if(pinFingerprints.has(k)){assert(pinFingerprints.get(k)===N(b),"radial fingerprint");radialLock++}pinFingerprints.set(k,N(b));if(D.length===3)distinct++;
 for(let {p,u,v,S,T} of maps){pc++;let av=[mod(a[0]+u*a[1],p),mod(a[0]+v*a[1],p)],bv=[mod(b[0]+u*b[1],p),mod(b[0]+v*b[1],p)];let ta=+T.has(av[1]),tb=+T.has(bv[1]),hits=ds.filter(L=>L%p===0).length;
 let lhs=0;for(let j=0;j<3;j++){let c=orbit(b)[j];let cv=[mod(c[0]+u*c[1],p),mod(c[0]+v*c[1],p)];lhs+=+(av[0]===cv[0]||av[1]===cv[1])}assert(lhs===hits,"exact root count");
 if(ta!==tb){opp++;assert(hits===0,"opposite tags")}else{same++;let persistent=(av[0]===0&&bv[0]===0)||(av[1]===0&&bv[1]===0);assert((hits===3)===persistent,"persistent");if(persistent)zero++;else if(mod(N(a)-N(b),p)===0&&N(a)%p!==0){assert(hits<=1,"equal nonzero radial");if(hits===1){assert(ds.some(L=>L%(p*p)===0),"double hit");doubleHits++}}else assert(hits<=2,"support cap")}
 hist[hits]++;localHist[hits]++}
 }
 rows.push({si:r.si,n,K:r.K,old:r.previousK,edges:n*n,localPairs:pairs,primeHitHistogram:localHist});
 }
 let exhaustive=0,exhaustiveRam=0,exhaustiveCommon=0;const pts=[];for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++)if(x||y)pts.push([x,y]);for(let a of pts)for(let b of pts){if(orbit(b).some(c=>key(c)===key(a)))continue;let {ram,g}=testPair(a,b);exhaustive++;if(ram===3)exhaustiveRam++;if(g>1)exhaustiveCommon++}
 return{kind:"RESEARCH_ONLY",rows,edges,orbitPairs:count,primeChecks:pc,ramifiedPairs:ram,nonunitGcdPairs:common,persistentPrimePairs:zero,sameTagPrimePairs:same,oppositeTagPrimePairs:opp,primeHitHistogram:hist,equalNonzeroRadialDoubleHits:doubleHits,distinctLocalTriples:distinct,repeatedPinnedFingerprints:radialLock,exhaustiveSmall:{orderedPairs:exhaustive,ramifiedPairs:exhaustiveRam,nonunitGcdPairs:exhaustiveCommon}}
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
