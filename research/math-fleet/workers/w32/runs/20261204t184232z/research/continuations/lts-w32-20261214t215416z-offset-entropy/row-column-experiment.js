function experiment(){
 const N=([x,y])=>x*x-x*y+y*y,sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],key=a=>a.join(","),gcd=(a,b)=>b?gcd(b,a%b):a;
 const factor=p=>{for(let x=-Math.ceil(2*Math.sqrt(p));x<=2*Math.sqrt(p);x++)for(let y=-Math.ceil(2*Math.sqrt(p));y<=2*Math.sqrt(p);y++)if(N([x,y])===p)return [x,y];throw Error("not split")};
 let ring=[];for(let x=-22;x<=22;x++)for(let y=-22;y<=22;y++)if(x||y)ring.push([x,y]);ring.sort((a,b)=>N(a)-N(b)||a[0]-b[0]||a[1]-b[1]);
 let seed=314159265;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296)};
 const palette=(A,B)=>{let h=new Map;for(let a of A.flat())for(let b of B.flat()){let l=N(sub(a,b));if(!l||!Number.isSafeInteger(l))throw Error("overlap or unsafe");h.set(l,(h.get(l)||0)+1)}return h};
 const diam=A=>{let d=0;for(let a of A)for(let b of A)d=Math.max(d,N(sub(a,b)));return d};
 const countDisk=t=>{let k=Math.ceil(Math.sqrt(4*t/3)),c=0;for(let x=-k;x<=k;x++)for(let y=-k;y<=k;y++)if(N([x,y])<=t)c++;return c};
 const sieve=n=>{let a=new Uint8Array(n+1),p=[];for(let i=2;i<=n;i++)if(!a[i]){p.push(i);if(i*i<=n)for(let j=i*i;j<=n;j+=i)a[j]=1}return p};
 const scopes=[[2,[7,13,19,31],[8,32,100]],[2,[7,13,61,73],[8,32,100]],[3,[7,13,19,61,73,97,151,181,193],[4,12,25]],[4,[7,13,19,31,61,67,73,79,103,109,127,139,181,193,199,211],[4,12]]];
 let out=[];for(let [g,ps,qs] of scopes)for(let q of qs){
  let fs=ps.map((p,i)=>{let z=factor(p);return i%2?[z[0]-z[1],-z[1]]:z});
  let ga=Array.from({length:g},(_,i)=>fs.slice(i*g,(i+1)*g).reduce(mul,[1,0])),gb=Array.from({length:g},(_,j)=>fs.filter((_,i)=>i%g===j).reduce(mul,[1,0]));
  let pools=gg=>gg.map(z=>ring.slice(0,Math.max(120,q*4)).map(v=>mul(z,v))),pa=pools(ga),pb=pools(gb),used=new Set;
  const pick=pool=>{let a=[];for(let z of pool){if(!used.has(key(z))){used.add(key(z));a.push(z)}if(a.length===q)break}if(a.length!==q)throw Error("quota");return a};
  let A=pa.map(pick),B=pb.map(pick),initial=palette(A,B).size,best=initial;
  for(let it=0;it<Math.min(700,Math.floor(1000000/(g*q)**2));it++){let side=rnd(2),i=rnd(g),j=rnd(q),cells=side?B:A,pool=(side?pb:pa)[i],old=cells[i][j],z=pool[rnd(pool.length)];if(used.has(key(z)))continue;cells[i][j]=z;let k=palette(A,B).size;if(k<best){best=k;used.delete(key(old));used.add(key(z))}else cells[i][j]=old}
  let h=palette(A,B),replay=new Map,labels=[...h.keys()],X=Math.max(...labels),primeGcd=labels.reduce(gcd,0),active=ps.map(p=>labels.some(l=>l%p===0)),P=ps.reduce((a,p)=>a*BigInt(p),1n),maxRadius=Math.max(...A.flat().concat(B.flat()).map(N));
  let primes=sieve(Math.ceil(Math.sqrt(X))),memo=new Map;
  const rep=n=>{if(memo.has(n))return memo.get(n);let t=n,r=6;for(let p of primes){if(p*p>t)break;if(t%p)continue;let e=0;while(t%p===0){t/=p;e++}if(p%3===2&&e%2){r=0;break}if(p%3===1)r*=e+1}if(r&&t>1){if(t%3===2)r=0;else if(t%3===1)r*=2}memo.set(n,r);return r};
  let sumLower=0,sumChain=0,sumVectors=0,cells=[],actualCollision=0,inj=0,maxActualMultiplicity=0;
  for(let i=0;i<g;i++)for(let j=0;j<g;j++){
   let p=ps[i*g+j],M=BigInt(N(ga[i]))*BigInt(N(gb[j]))/BigInt(p),delta=Math.min(diam(A[i]),diam(B[j])),cap=countDisk(Number(BigInt(delta)/M)),vectors=new Map;
   for(let a of A[i])for(let b of B[j]){let z=sub(b,a),l=(BigInt(2*z[0]-z[1])**2n+3n*BigInt(z[1])**2n)/4n;if(l%BigInt(p))throw Error("cover");let L=Number(l);replay.set(L,(replay.get(L)||0)+1);let k=key(z);vectors.set(k,(vectors.get(k)||0)+1)}
   let act=Math.max(...vectors.values()),low=Math.max(Math.ceil(q*q/cap),2*q-1);if(act>cap||vectors.size<low)throw Error("capacity");
   if(BigInt(delta)<M){inj++;if(vectors.size!==q*q)throw Error("injection")}if(vectors.size<q*q)actualCollision++;
   maxActualMultiplicity=Math.max(maxActualMultiplicity,act);sumLower+=low;sumChain+=2*q-1;sumVectors+=vectors.size;cells.push({i,j,p,M:M.toString(),delta,cap,actualMultiplicity:act,vectors:vectors.size,lower:low})
  }
  if(replay.size!==h.size||[...h].some(([l,c])=>replay.get(l)!==c))throw Error("replay");
  let env=0,envSum=0;for(let L of labels){let w=0;for(let p of ps)if(L%p===0)w+=rep(L/p);env=Math.max(env,w);envSum+=w}if(sumVectors>envSum)throw Error("envelope");
  let kBound=Math.ceil(sumLower/env),chainBound=Math.ceil(sumChain/env);if(kBound>h.size)throw Error("bound");
  let cpts=[[0,0],...ring],control=palette([cpts.slice(0,g*q)],[cpts.slice(g*q,2*g*q)]).size;
  out.push({g,ps,q,n:g*q,initial,optimized:h.size,control,X,primeGcd,active,P:P.toString(),subperiod:BigInt(maxRadius)<P*P,weightedMass:ps.reduce((a,p)=>a+Math.log(p)/p,0),edges:(g*q)**2,sumLower,sumChain,sumVectors,env,envSum,kBound,chainBound,actualCollision,inj,maxActualMultiplicity,A,B,cells})
 }return out
}
console.log(JSON.stringify(experiment(),null,2));
