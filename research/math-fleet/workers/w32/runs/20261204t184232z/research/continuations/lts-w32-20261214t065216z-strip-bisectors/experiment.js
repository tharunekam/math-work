function experiment(){
 const mod=(x,p)=>(x%p+p)%p,N=(x,y)=>x*x-x*y+y*y,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const scopes=[[[7,31,127],[1,3,9],12],[[7,31,127],[2,4,8],20],[[13,43,109],[1,5,11],16],[[13,43,109],[2,5,10],24],[[19,61,127],[2,6,12],32],[[19,61,127],[3,8,15],48]];
 let cases=[],proposals=0,accepted=0;
 for(let si=0;si<scopes.length;si++){
 const [ps,qs,n]=scopes[si],P=ps.reduce((a,b)=>a*b,1),R=Math.floor(Math.sqrt(P)/3),roots=ps.map(p=>Array.from({length:p},(_,x)=>x).filter(x=>(x*x+x+1)%p===0));
 let pts=[];for(let x=-2*R;x<=2*R;x++)for(let y=-2*R;y<=2*R;y++){let L=N(x,y);if(L<=R*R)pts.push({x,y,L,r:ps.map((p,i)=>roots[i].map(t=>mod(x+t*y,p)))})}
 pts.sort((a,b)=>a.L-b.L||a.x-b.x||a.y-b.y);
 for(let seed=1;seed<=3;seed++){
 let state=(si+1)*100003+seed*97;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)};
 let sets=ps.map((p,i)=>[0,1].map(()=>{let s=new Set;while(s.size<qs[i])s.add(rnd(p));return s}));
 let good=z=>z.r.every(([u,v],i)=>sets[i][0].has(u)!==sets[i][1].has(v));
 let get=()=>pts.filter(good);
 let before=get();
 function save(kind){
 let W=get();if(W.length<2*n){cases.push({si,seed,kind,available:W.length,n,failed:true});return}
 W=W.slice(0,2*n);
 let A=W.slice(0,n),B=W.slice(n);
 let d=(a,b)=>N(a.x-b.x,a.y-b.y),hist=new Map;
 function upd(L,k){let v=(hist.get(L)||0)+k;if(v)hist.set(L,v);else hist.delete(L)}
 for(let a of A)for(let b of B)upd(d(a,b),1);
 let initial=hist.size,swaps=0;
 for(let t=0;t<600;t++){
 let i=rnd(n),j=rnd(n),a=A[i],b=B[j];
 let old=hist.size;
 for(let k=0;k<n;k++){if(k!==j){upd(d(a,B[k]),-1);upd(d(b,B[k]),1)}if(k!==i){upd(d(A[k],b),-1);upd(d(A[k],a),1)}}
 if(hist.size<=old){A[i]=b;B[j]=a;swaps++}
 else for(let k=0;k<n;k++){if(k!==j){upd(d(b,B[k]),-1);upd(d(a,B[k]),1)}if(k!==i){upd(d(A[k],a),-1);upd(d(A[k],b),1)}}
 }
 let exact=new Set;for(let a of A)for(let b of B)exact.add(d(a,b));if(exact.size!==hist.size||[...exact].some(L=>!hist.has(L)))throw Error("hist");
 let K=exact.size,primitive=[...exact].reduce(gcd,0),radius2=Math.max(...W.map(z=>z.L));
 cases.push({si,seed,kind,ps,qs,roots,P,R,n,available:get().length,radius2,initial,K,primitive,swaps,sets:sets.map(t=>t.map(s=>[...s].sort((a,b)=>a-b))),A:A.map(z=>[z.x,z.y]),B:B.map(z=>[z.x,z.y]),palette:[...exact].sort((a,b)=>a-b)});
 }
 save("random");
 // Coupled coordinate descent: choose one swap in one strip, optimize lexicographically
 // the number of near-origin candidates (weighted by 1+R^2-N).
 function score(){let a=0;for(let z of pts)if(good(z))a+=1+R*R-z.L;return a}
 let best=score();
 for(let t=0;t<180;t++){let i=rnd(ps.length),j=rnd(2),s=sets[i][j],old=[...s][rnd(s.size)],v=rnd(ps[i]);if(s.has(v))continue;proposals++;s.delete(old);s.add(v);let x=score();if(x>=best){best=x;accepted++}else{s.delete(v);s.add(old)}}
 save("coupled");
 }}
 return {scopes,cases,proposals,accepted};
}
console.log(JSON.stringify(experiment(),null,2));
