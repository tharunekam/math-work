function adaptive(input){
const N=([x,y])=>x*x-x*y+y*y,dist=(a,b)=>N([a[0]-b[0],a[1]-b[1]]),mod=(x,p)=>(x%p+p)%p;
function solve(points,p,q,roots){
 let par=Array.from({length:2*p},(_,i)=>i),size=par.map(()=>1);
 function f(x){while(par[x]!==x){par[x]=par[par[x]];x=par[x]}return x}
 for(let [x,y] of points){let a=f(mod(x+roots[0]*y,p)),b=f(p+mod(x+roots[1]*y,p));if(a!==b){if(size[a]<size[b])[a,b]=[b,a];par[b]=a;size[a]+=size[b]}}
 let comps=new Map;for(let i=0;i<2*p;i++){let a=f(i);if(!comps.has(a))comps.set(a,[[],[]]);comps.get(a)[+(i>=p)].push(i%p)}
 let cs=[...comps.values()],isoL=[],isoR=[],active=[];for(let [a,b] of cs){if(!a.length)isoR.push(...b);else if(!b.length)isoL.push(...a);else active.push([a,b])}
 // Pick left-oriented components. Their right count must be p-q, after isolated vertices.
 let dp=Array(q+1).fill(0n);dp[0]=1n;let history=[dp],mask=(1n<<BigInt(p-q+1))-1n;
 for(let [a,b] of active){let next=dp.slice();for(let l=a.length;l<=q;l++)next[l]|=(dp[l-a.length]<<BigInt(b.length))&mask;dp=next;history.push(dp)}
 let l=-1,r=-1;outer:for(let i=Math.max(0,q-isoL.length);i<=q;i++)for(let j=Math.max(0,p-q-isoR.length);j<=p-q;j++)if((dp[i]>>BigInt(j))&1n){l=i;r=j;break outer}
 if(l<0)return null;
 let S=isoL.slice(0,q-l),nonT=isoR.slice(0,p-q-r);
 for(let i=active.length-1;i>=0;i--){let [a,b]=active[i];if((history[i][l]>>BigInt(r))&1n)continue;if(l<a.length||r<b.length||!((history[i][l-a.length]>>BigInt(r-b.length))&1n))throw Error("backtrack");S.push(...a);nonT.push(...b);l-=a.length;r-=b.length}
 if(l||r)throw Error("backtrack origin");let excluded=new Set(nonT),T=Array.from({length:p},(_,i)=>i).filter(i=>!excluded.has(i)),s=new Set(S),t=new Set(T);
 if(S.length!==q||T.length!==q||points.some(([x,y])=>s.has(mod(x+roots[0]*y,p))===t.has(mod(x+roots[1]*y,p))))throw Error("bad reconstructed sets");
 return [S.sort((a,b)=>a-b),T];
}
let rows=[],checks=0,rejected=0,accepted=0;
for(let x of input.rows.filter(z=>z.kind==="palette-offsets")){
 let {n,ps,qs,roots}=x,state=1234567+x.si*100003+x.seed*7919;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)};
 let A=x.A.map(z=>z.slice()),B=x.B.map(z=>z.slice()),h=new Map,ids=new Set([...A,...B].map(z=>z.join(",")));
 function upd(L,k){let v=(h.get(L)||0)+k;if(v<0)throw Error("hist negative");if(v)h.set(L,v);else h.delete(L)}
 for(let a of A)for(let b of B)upd(dist(a,b),1);
 function solveAll(W){let ss=[];for(let i=0;i<ps.length;i++){checks++;let s=solve(W,ps[i],qs[i],roots[i]);if(!s)return null;ss.push(s)}return ss}
 let sets=solveAll([...A,...B]);if(!sets)throw Error("initial infeasible");
 let pts=[],R=Math.ceil(Math.sqrt(x.radius2)*1.15),M=Math.ceil(2*R/Math.sqrt(3));for(let i=-M;i<=M;i++)for(let j=-M;j<=M;j++)if(N([i,j])<=R*R)pts.push([i,j]);pts.sort((a,b)=>N(a)-N(b)||a[0]-b[0]||a[1]-b[1]);
 let moveAccept=0,colorAccept=0,initialK=h.size,initialRadius=x.radius2;
 for(let t=0;t<15000;t++){
 let old=h.size;
 if(rnd(4)===0){let i=rnd(n),j=rnd(n),a=A[i],b=B[j];for(let k=0;k<n;k++){if(k!==j){upd(dist(a,B[k]),-1);upd(dist(b,B[k]),1)}if(k!==i){upd(dist(A[k],b),-1);upd(dist(A[k],a),1)}}if(h.size<=old){A[i]=b;B[j]=a;colorAccept++}else for(let k=0;k<n;k++){if(k!==j){upd(dist(b,B[k]),-1);upd(dist(a,B[k]),1)}if(k!==i){upd(dist(A[k],a),-1);upd(dist(A[k],b),1)}}
 }else{
 let C=rnd(2)?A:B,E=C===A?B:A,i=rnd(n),z=C[i],w;
 // Try local lattice moves frequently, with occasional global replacements.
 if(rnd(3)!==0){let dx=rnd(9)-4,dy=rnd(9)-4;w=[z[0]+dx,z[1]+dy];if(N(w)>R*R)continue}else w=pts[rnd(pts.length)];
 if(ids.has(w.join(",")))continue;
 for(let v of E){upd(dist(z,v),-1);upd(dist(w,v),1)}
 let keep=false;
 if(h.size<old||(h.size===old&&N(w)<=N(z))){C[i]=w;let s=solveAll([...A,...B]);if(s){sets=s;ids.delete(z.join(","));ids.add(w.join(","));moveAccept++;accepted++;keep=true}else{rejected++;C[i]=z}}
 if(!keep)for(let v of E){upd(dist(w,v),-1);upd(dist(z,v),1)}
 }
 }
 let exact=new Map;for(let a of A)for(let b of B){let L=dist(a,b);exact.set(L,(exact.get(L)||0)+1)}if(exact.size!==h.size||[...exact].some(([L,v])=>h.get(L)!==v))throw Error("hist mismatch");
 let gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);let palette=[...exact.keys()].sort((a,b)=>a-b);
 let radius2=Math.max(...A.map(N),...B.map(N));rows.push({...x,kind:"adaptive-component",A,B,sets,palette,K:palette.length,initialK,initialRadius,radius2,primitive:palette.reduce(gcd,0),smallPrimes:ps.filter(p=>p*p<=4*radius2).length,activePrimes:ps.filter(p=>palette.some(L=>L%p===0)),moveAccept,colorAccept});
}
return {rows,checks,rejected,accepted};
}
const fs=require('fs'); console.log(JSON.stringify(adaptive(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
