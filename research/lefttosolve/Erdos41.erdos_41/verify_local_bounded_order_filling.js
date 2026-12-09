function verifyLocalBoundedOrderFilling(){
  const counts={donors:0,tripleWords:0,cyclicVertices:0,cyclicEdges:0,sectionVectors:0,wrapChecks:0,pathBounds:0,relations:0,fillingTerms:0,partialBounds:0,freeVectorChecks:0,markCases:0,markCocycleChecks:0,markAverages:0,siteBounds:0,nonzeroRelations:0,nonunitGcd:0,multistepPaths:0};
  const ok=(x,msg)=>{if(!x)throw Error(msg)};
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const zero=n=>Array(n).fill(0), add=(x,y,k=1)=>x.map((v,i)=>v+k*y[i]),scale=(x,k)=>x.map(v=>k*v),eq=(a,b)=>a.every((x,i)=>x===b[i]),dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),deg=v=>v.reduce((s,x)=>s+x,0),ord=v=>v.reduce((s,x)=>s+Math.max(x,0),0),mod=(x,m)=>((x%m)+m)%m;
  function words(A,k){let n=A.length,out=[];function visit(start,left,v,t){if(!left){out.push({v:v.slice(),t});return}for(let i=start;i<n;i++){v[i]++;visit(i,left-1,v,t+A[i]);v[i]--}}visit(0,k,zero(n),0);return out}
  function greedy(n){let A=[0];for(let x=1;A.length<n;x++){let B=A.concat(x),W=words(B,3);if(new Set(W.map(w=>w.t)).size===W.length)A=B}return A}
  let seed=418123;const random=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m};
  const donors=[];
  for(let n=2;n<=8;n++){const a=greedy(n);donors.push(a,a.map(x=>3*x+17));if(n>=4)donors.push(a.filter((_,i)=>i!==1).map(x=>2*x-9))}
  // Randomized genuine finite donors, independently checked by triple enumeration.
  for(let rep=0;rep<18;rep++){let A=[0];for(let i=1;i<6;i++){let x=A.at(-1)+1+random(13);for(;;x++){let b=A.concat(x),W=words(b,3);if(new Set(W.map(w=>w.t)).size===W.length){A=b;break}}}donors.push(A)}
  for(const A of donors){
    const n=A.length,L=A.at(-1)-A[0],q=3*L,g=A.reduce((s,x)=>gcd(s,x-A[0]),0),m=q/g,Q=zero(n);Q[n-1]=3;Q[0]=-3;
    const W=words(A,3),C=W.length;ok(new Set(W.map(w=>w.t)).size===C,"B3 donor");ok(C===n*(n+1)*(n+2)/6,"triple count");
    const S=new Set(W.map(w=>mod((w.t-3*A[0])/g,m)));ok(S.size===C-1,"endpoint merge");
    const M=Math.floor(m/S.size),k0=2*M-1,R=6*k0,H=3*R+3;ok(M>=1&&M*n**3<=18*L,"density bound");
    counts.donors++;counts.tripleWords+=C;counts.cyclicVertices+=m;if(g>1)counts.nonunitGcd++;
    const edges=new Map();for(const u of W)for(const v of W){let d=mod((u.t-v.t)/g,m);if(d&&!edges.has(d))edges.set(d,add(u.v,v.v,-1))}
    counts.cyclicEdges+=edges.size;
    const dist=Array(m).fill(-1),path=Array(m),b=Array(m);dist[0]=0;path[0]=[0];b[0]=zero(n);let queue=[0];
    for(let k=0;k<queue.length;k++){let x=queue[k];for(const [d,v] of edges){let y=mod(x+d,m);if(dist[y]!==-1)continue;dist[y]=dist[x]+1;path[y]=path[x].concat(y);b[y]=add(b[x],v);queue.push(y)}}
    ok(queue.length===m,"connected");
    const sec=Array(m);
    for(let r=0;r<m;r++){
      const k=dist[r],t=r*g;ok(k<=k0,"shortest path cap");counts.pathBounds++;if(k>1)counts.multistepPaths++;
      // Independently count disjoint translated cells at even path vertices.
      let occupied=new Set();for(let i=0;i<path[r].length;i+=2)for(const s of S){let v=mod(s+path[r][i],m);ok(!occupied.has(v),"even geodesic overlap");occupied.add(v)}
      const s=dot(A,b[r]),j=(t-s)/q;ok(Number.isInteger(j)&&Math.abs(j)<=k,"integer carry");counts.wrapChecks++;
      const c=add(b[r],Q,j);ok(deg(c)===0&&dot(A,c)===t&&ord(c)<=R,"section vector");sec[r]=c;counts.sectionVectors++;
    }
    function section(t){ok(Math.abs(t)<q&&t%g===0,"section domain");return t<0?scale(sec[-t/g],-1):sec[t/g]}
    const relations=[];
    for(let order=4;order<=6;order++){
      const seen=new Map();
      for(const w of words(A,order)){if(seen.has(w.t)){const z=add(w.v,seen.get(w.t),-1);if(ord(z)>0&&relations.length<30)relations.push(z)}else seen.set(w.t,w.v)}
    }
    // Construct further genuine zero-evaluation vectors from the checked section.
    for(let i=0;i<12;i++){let u=random(m),v=random(m),w=mod(u+v,m),j=(u+v-w)/m;relations.push(add(add(add(sec[u],sec[v]),sec[w],-1),Q,-j))}
    for(const z of relations){
      ok(deg(z)===0&&dot(A,z)===0,"test relation");const h=ord(z);counts.relations++;if(h)counts.nonzeroRelations++;
      const pos=[],neg=[];for(let i=0;i<n;i++){for(let j=0;j<z[i];j++)pos.push(i);for(let j=0;j<-z[i];j++)neg.push(i)}
      ok(pos.length===h&&neg.length===h,"pairing");
      // Independently scramble pairing.
      for(let i=neg.length-1;i>0;i--){let j=random(i+1);[neg[i],neg[j]]=[neg[j],neg[i]]}
      const pairs=pos.map((x,i)=>[x,neg[i]]);let t=0,total=zero(n);
      while(pairs.length){let k=pairs.findIndex(([x,y])=>t===0||(t>0?A[x]-A[y]<0:A[x]-A[y]>0));ok(k>=0,"opposite sign choice");let [x,y]=pairs.splice(k,1)[0],next=t+A[x]-A[y];ok(Math.abs(next)<=L,"partial cap");counts.partialBounds++;
        let d=zero(n);d[x]++;d[y]--;const fill=add(add(d,section(t)),section(next),-1);
        ok(deg(fill)===0&&dot(A,fill)===0&&ord(fill)<=2*R+1,"bounded fill");total=add(total,fill);t=next;counts.fillingTerms++;
      }
      ok(t===0&&eq(z,total),"free vector telescoping");counts.freeVectorChecks++;
    }
    for(let rep=0;rep<4;rep++){
      let f=A.map(()=>random(31)-15),markQ=dot(Q,f),marks=sec.map(c=>dot(c,f));let eps=0;
      // Only the cocycles used for site-wise averaging are needed for this test.
      for(let a=0;a<n;a++){
        let u=(A[a]-A[0])/g,acc=0;
        for(let v=0;v<m;v++){let w=mod(u+v,m),j=(u+v-w)/m,delta=marks[u]+marks[v]-marks[w]-j*markQ;
          if(v<4){let relation=add(add(add(sec[u],sec[v]),sec[w],-1),Q,-j);ok(deg(relation)===0&&dot(A,relation)===0&&ord(relation)<=H&&dot(relation,f)===delta,"mark relation")}
          eps=Math.max(eps,Math.abs(delta));acc+=delta;counts.markCocycleChecks++;
        }
        // q times the average equals q*mark(c(u)) - (u*g)*mark(Q).
        ok(acc*g===q*marks[u]-u*g*markQ,"exact average");counts.markAverages++;
        eps=Math.max(eps,Math.abs(f[a]-f[0]-marks[u]));
      }
      for(let a=0;a<n;a++){ok(Math.abs(L*(f[a]-f[0])-(A[a]-A[0])*(f[n-1]-f[0]))<=2*L*eps,"affine bound");counts.siteBounds++}
      counts.markCases++;
    }
  }
  return counts;
}
