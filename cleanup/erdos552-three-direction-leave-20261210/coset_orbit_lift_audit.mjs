function audit(){
 const assert=b=>{if(!b)throw Error("assertion failed")};
 let counts={fieldDimensions:0,cosetProfiles:0,orbitChecks:0,graphCases:0,vertices:0,wedges:0,actualLabelChecks:0};
 for(const [p,n,c] of [[7,1,0],[7,2,3],[7,3,2],[13,1,0],[13,2,2],[19,1,0],[19,2,2],[31,1,0]]){
  const Q=p**n,mod=x=>((x%p)+p)%p,ds=x=>Array.from({length:n},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((s,v,i)=>s+mod(v)*p**i,0),add=(a,b)=>enc(ds(a).map((v,i)=>v+ds(b)[i])),neg=a=>enc(ds(a).map(v=>-v)),mul=(a,b)=>{let v=Array(2*n-1).fill(0),A=ds(a),B=ds(b);for(let i=0;i<n;i++)for(let j=0;j<n;j++)v[i+j]+=A[i]*B[j];for(let i=2*n-2;i>=n;i--)v[i-n]+=c*v[i];return enc(v.slice(0,n))},scl=(a,z)=>enc(ds(a).map(v=>v*z)),rep=a=>Math.min(a,neg(a));
  const z=Array.from({length:p-2},(_,i)=>i+2).find(x=>mod(x*x+x+1)===0),w=mod(-z);
  assert(mod(w*w-w+1)===0);let sq=new Set();for(let a=1;a<Q;a++)sq.add(mul(a,a));assert(sq.size===(Q-1)/2);const ns=Array.from({length:Q-1},(_,i)=>i+1).find(x=>!sq.has(x));
  const orbits=[];let seen=new Set();for(let a=1;a<Q;a++)if(rep(a)===a&&!seen.has(a)){let o=[a,rep(scl(a,z)),rep(scl(a,mod(z*z)))];assert(new Set(o).size===3);o.forEach(x=>seen.add(x));orbits.push(o)}
  assert(seen.size===(Q-1)/2);counts.fieldDimensions++;
  for(let d=0;d<n;d++){let h=p**d;for(let L=0;L<=(p-1)/2;L++){let diff=new Set();for(let j=-L;j<=L;j++)for(let a=0;a<h;a++)diff.add(mod(j)*h+a);
   let S=new Set(),E=0;for(let a=1;a<=(p-1)/2;a++)if(!S.has(a)){let o=[a,Math.min(mod(a*z),p-mod(a*z)),Math.min(mod(a*z*z),p-mod(a*z*z))];o.forEach(x=>S.add(x));if(o.filter(x=>x<=L).length===2)E++}
   const F=t=>[0,2,6,6][t];let loss=0,two=0;for(const o of orbits){let t=o.filter(a=>diff.has(a)).length;loss+=F(t);two+=t===2;counts.orbitChecks++}
   assert(two===h*E);assert(loss===h*(2*L+1+2*E)-1);
   let matches=[];for(const scale of [1,ns]){let bad=new Set([...diff].map(x=>mul(x,scale))),vis=new Set(),pairs=[];for(let a=1;a<Q;a++)if(!vis.has(a)){let cyc=[];let x=a;do{cyc.push(x);vis.add(x);x=scl(x,w)}while(x!==a);assert(cyc.length===6);let good=cyc.map(x=>!bad.has(neg(mul(x,x))));let best=[];for(let m=0;m<64;m++){let used=new Set(),cur=[],ok=true;for(let i=0;i<6;i++)if((m>>i)&1){let j=(i+1)%6;if(!good[i]||!good[j]||used.has(i)||used.has(j)){ok=false;break}used.add(i);used.add(j);cur.push([cyc[i],cyc[j]])}if(ok&&cur.length>best.length)best=cur}pairs.push(...best)}matches.push({scale,pairs});counts.actualLabelChecks++}
   const K=Q-h*(2*L+1+2*E);assert(Math.max(...matches.map(m=>2*m.pairs.length))>=K);if(Q%4===3)assert(matches.every(m=>2*m.pairs.length===K));else assert(matches.reduce((s,m)=>s+2*m.pairs.length,0)===2*K);counts.cosetProfiles++;
   if(n>1&&K>=4&&(L===0||L===1||L===Math.floor((p-1)/4))){let best=matches.sort((a,b)=>b.pairs.length-a.pairs.length)[0],k=Math.min(8,K),pairs=best.pairs.slice(0,k/2),B=pairs.flat(),D0=[];
    for(let j=0;j<=L;j++)for(let a=0;a<h;a++)D0.push(mul(add(a,scl(h,mod(j-L*((p+1)/2)))),best.scale));
    assert(new Set(D0).size===h*(L+1));let S0=new Set(D0);assert(D0.every(x=>S0.has(neg(x))));let D=new Set();let r=Math.min(D0.length,17);if(r%2===1&&S0.has(0))D.add(0);else if(r%2===1)r--;for(let x of D0)if(x!==0&&D.size<r&&!D.has(x)){D.add(x);D.add(neg(x))}assert(D.size===r);
    let labels=[0,...B],nV=labels.length*Q,A=Array.from({length:nV},()=>new Set()),live=v=>!(v<Q&&D.has(v)),idx=new Map(labels.map((x,i)=>[x,i])),v=(a,x)=>idx.get(a)*Q+x,edge=(a,b,ins)=>{assert(a!==b&&live(a)&&live(b));assert(A[a].has(b)!==ins&&A[b].has(a)!==ins);if(ins){A[a].add(b);A[b].add(a)}else{A[a].delete(b);A[b].delete(a)}};
    for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++)for(let x=0;x<Q;x++){let a=i*Q+x,b=j*Q+add(mul(labels[i],labels[j]),neg(x));if(live(a)&&live(b))edge(a,b,true)}
    for(let b of B)for(let x of D)edge(v(b,neg(x)),v(b,add(mul(b,b),x)),true);
    for(let [b,c] of pairs)for(let x of D)edge(v(b,add(mul(b,b),x)),v(c,add(mul(c,c),neg(x))),false);
    let wedges=new Set();for(let i=0;i<nV;i++)if(live(i)){assert(A[i].size===k);counts.vertices++;let adj=[...A[i]].sort((a,b)=>a-b);for(let a=0;a<k;a++)for(let b=a+1;b<k;b++){let key=adj[a]*nV+adj[b];assert(!wedges.has(key));wedges.add(key);counts.wedges++}}counts.graphCases++;
   }
  }}
 }return counts;
}
console.log(JSON.stringify(audit(),null,2));
