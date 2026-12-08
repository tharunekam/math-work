"use strict";
function genericFourSpecialization(p,points){
 const mod=v=>(v%p+p)%p,pow=(v,e)=>{let r=1;for(;e;e=Math.floor(e/2),v=mod(v*v))if(e%2)r=mod(r*v);return r;};
 if(p%4!==3||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(d=>p%d===0))throw Error("need a prime congruent to three mod four");
 const code=(a,b)=>mod(a)+p*mod(b),re=x=>x%p,im=x=>Math.floor(x/p);
 const add=(x,y)=>code(re(x)+re(y),im(x)+im(y)),neg=x=>code(-re(x),-im(x)),sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>code(re(x)*re(y)-im(x)*im(y),re(x)*im(y)+im(x)*re(y)),sc=(x,a)=>code(re(x)*a,im(x)*a);
 const P=points.map(pt=>pt.map(z=>mod(z))),sq=(x,y)=>add(mul(x,x),mul(y,y)),d2=(u,v)=>sq(sub(u[0],v[0]),sub(u[1],v[1]));
 const S=[],edges=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){edges.push([i,j]);S.push(d2(P[i],P[j]));}if(S.includes(0)||new Set(S).size!==5)throw Error("expected exactly one old equality");S.splice(0,S.length,...new Set(S));
 const inv=x=>{if(!x)throw Error("zero denominator");return pow(x,p-2);};
 function roots(t){if(!t)return[0];const r=pow(t,(p+1)/4);if(mod(r*r)===t)return[r,mod(-r)];
   const s=pow(mod(-t),(p+1)/4);if(mod(-s*s)!==t)throw Error("square root");return [code(0,s),code(0,-s)];}
 function axis(i,j,offset=0){
   const [x,y]=P[i],[z,t]=P[j];return [mod(2*(z-x)),mod(2*(t-y)),mod(z*z+t*t-x*x-y*y+offset)];
 }
 function lc(i,r,line){
   const [a,b,c]=line,[x,y]=P[i],den=mod(a*a+b*b),q=inv(den),shift=mod(c-a*x-b*y),h=mod(r*den-shift*shift);
   return roots(h).map(k=>[add(mod(x+mod(a*shift)*q),sc(k,mod(-b*q))),add(mod(y+mod(b*shift)*q),sc(k,mod(a*q)))]);
 }
 function ll(L,M){const [a,b,c]=L,[d,e,f]=M,q=inv(mod(a*e-b*d));return [[mod(mod(c*e-b*f)*q),mod(mod(a*f-c*d)*q)]];}
 const groups=new Map(),cores=[],defects=[],types={twoOld:0,oneOld:0,zeroOld:0};let descriptors=0,branches=0,tangent=0;
 function visit(type,tag,G){
   descriptors++;if(G.length===1&&type!=="zeroOld")tangent++;for(const Z of G){
     branches++;const D=P.map(Y=>d2(Z,Y)),isCore=P.findIndex(Y=>Y[0]===Z[0]&&Y[1]===Z[1]);
     if(isCore>=0){
       if(G.filter(z=>z[0]===Z[0]&&z[1]===Z[1]).length!==1)throw Error("multiple core root");
       cores.push([tag,isCore]);continue;
     }
     const F=[...new Set(D.filter(x=>!S.includes(x)))].sort((a,b)=>a-b);
     if(!D.every(Boolean)||F.length===0){defects.push({type,tag,Z,D});continue;}
     if(F.length>2)throw Error("fixed pattern gained a third new value");types[type]++;
     const key=F.join(",");if(!groups.has(key))groups.set(key,[]);groups.get(key).push({type,tag,Z});
   }
 }
 for(const [i,j] of edges)for(let a=0;a<S.length;a++)for(let b=0;b<S.length;b++)
   visit("twoOld",[i,j,a,b],lc(i,S[a],axis(i,j,S[a]-S[b])));
 for(let i=0;i<4;i++)for(let a=0;a<S.length;a++)for(const [j,k] of edges)if(i!==j&&i!==k)
   visit("oneOld",[i,a,j,k],lc(i,S[a],axis(j,k)));
 for(let t=0;t<edges.length;t++)for(let u=t+1;u<edges.length;u++){
   const [i,j]=edges[t],[k,l]=edges[u];visit("zeroOld",[i,j,k,l],ll(axis(i,j),axis(k,l)));
 }
 const histogram={};for(const L of groups.values())histogram[L.length]=(histogram[L.length]||0)+1;
 const max=Math.max(...Array.from(groups.values(),u=>u.length));return {allGroups:[...groups],p,points,S,descriptors,branches,tangent,coreBranches:cores.length,defects,types,groups:groups.size,histogram,max,largest:[...groups].filter(([k,v])=>v.length===max).slice(0,4)};
}
function maximalThreeLabelExtension(groups){
 const data=groups.map(([key,v])=>({id:key,labels:key.split(",").map(Number),v}));const singles=data.filter(g=>g.labels.length===1),pairs=data.filter(g=>g.labels.length===2),all=new Map();
 function put(L){const v=[...new Set(L)].sort((a,b)=>a-b);if(v.length<=3)all.set(v.join(","),v);}
 put([]);for(const s of singles)put(s.labels);for(const a of singles)for(const b of singles)for(const c of singles)put([...a.labels,...b.labels,...c.labels]);
 for(const a of pairs){put(a.labels);for(const s of singles)put([...a.labels,...s.labels]);for(const b of pairs)if(b.labels.includes(a.labels[0])||b.labels.includes(a.labels[1]))put([...a.labels,...b.labels]);}
 let cap=0,distinct=0,largest=[];const totals={};
 for(const [k,L] of all){const allowed=data.filter(g=>g.labels.every(y=>L.includes(y))),desc=allowed.flatMap(g=>g.v),unique=new Set(desc.map(x=>x.Z.join(','))).size;cap=Math.max(cap,desc.length);distinct=Math.max(distinct,unique);totals[desc.length]=(totals[desc.length]||0)+1;if(desc.length>=7)largest.push([L,desc.length,unique]);}
 return {palettes:all.size,descriptions:cap,residueSites:distinct,histogram:totals,large:largest.sort((a,b)=>b[1]-a[1]).slice(0,15)};
}
function variableFourSpecialization(prime,points){
 const p=prime,mod=x=>(x%p+p)%p,inv=x=>{if(x===0)throw Error("singular");let r=1,n=p-2;for(;n;n=Math.floor(n/2),x=mod(x*x))if(n%2)r=mod(r*x);return r;};
 const P=points.map(v=>v.map(mod)),sq=(a,b)=>mod((a[0]-b[0])**2+(a[1]-b[1])**2),norm=a=>sq(a,[0,0]);
 const edges=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)edges.push([i,j]);
 const R=[...new Set(edges.map(([i,j])=>sq(P[i],P[j])))];if(R.length!==5)throw Error("wrong initial palette");
 const conditions=edges.map(([i,j])=>({type:"bisector",i,j}));for(let o=0;o<4;o++)for(let a=0;a<5;a++)conditions.push({type:"circle",o,a});
 const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 function freshPins(rule){return [0,1,2,3].filter(i=>i!==(rule.type==="circle"?rule.o:rule.j));}
 function point(rule,t){
   if(rule.type==="bisector"){const [a,b]=[P[rule.i],P[rule.j]];return [mod((a[0]+b[0])*inv(2)-t*(b[1]-a[1])),mod((a[1]+b[1])*inv(2)+t*(b[0]-a[0]))];}
   const [i,j]=edges.find(([i,j])=>sq(P[i],P[j])===R[rule.a]),[a,b]=[P[i],P[j]],z=inv(mod(1+t*t)),x=b[0]-a[0],y=b[1]-a[1];
   return [mod(P[rule.o][0]+mod((1-t*t)*x-2*t*y)*z),mod(P[rule.o][1]+mod(2*t*x+(1-t*t)*y)*z)];
 }
 function recover(sites,ds){
   const [a,b,c]=sites.map(i=>P[i]),x=2*(b[0]-a[0]),y=2*(b[1]-a[1]),v=2*(c[0]-a[0]),w=2*(c[1]-a[1]),K=inv(mod(x*w-y*v));
   const u=mod(norm(b)-norm(a)+ds[0]-ds[1]),z=mod(norm(c)-norm(a)+ds[0]-ds[2]);return [mod(mod(u*w-y*z)*K),mod(mod(x*z-u*v)*K)];
 }
 let rows=[];for(let idx=0;idx<conditions.length;idx++){const r=conditions[idx],P0=freshPins(r);let t=13,Z,sp;
   for(;;){Z=point(r,t);sp=P0.map(i=>sq(Z,P[i]));if(new Set([0,...R,...sp]).size===9)break;if(++t>100)throw Error("no generic input");}
   const matches=[];
   for(let j=0;j<conditions.length;j++){const q=conditions[j],Q0=freshPins(q);
     for(const f of perms){const ds=f.map(i=>sp[i]),Y=recover(Q0,ds),all=P.map(x=>sq(Y,x));
       if(!Q0.every((i,b)=>all[i]===ds[b]))continue;
       if(q.type==="bisector"?all[q.i]!==all[q.j]:all[q.o]!==R[q.a])continue;
       matches.push({rule:j,perm:f,Y});
     }
   }
   rows.push({idx,rule:r,t,Z,sp,count:matches.length,matches});
 }
 return {p,points,max:Math.max(...rows.map(x=>x.count)),histogram:rows.reduce((s,x)=>(s[x.count]=(s[x.count]||0)+1,s),{}),rows};
}
function genericObserverTypes(P){
 const sub=(u,v)=>[u[0]-v[0],u[1]-v[1]],dot=(u,v)=>u[0]*v[0]+u[1]*v[1],norm=u=>dot(u,u),sq=(u,v)=>norm(sub(u,v)),sum=(u,v)=>[u[0]+v[0],u[1]+v[1]],scale=(k,v)=>[k*v[0],k*v[1]],J=v=>[-v[1],v[0]];
 const edges=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)edges.push([i,j]);
 const R=[...new Set(edges.map(([i,j])=>sq(P[i],P[j])))];if(R.length!==5||R.includes(0n))return null;
 const dirs=edges.map(([i,j])=>({type:"B",i,j}));for(let o=0;o<4;o++)for(let a=0;a<5;a++)dirs.push({type:"C",o,a});
 const fresh=r=>[0,1,2,3].filter(i=>i!==(r.type==="B"?r.j:r.o)),perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
 const good=d=>{if(!d)return false;while(d%4n===0n)d/=4n;return (d%8n+8n)%8n!==7n;};
 const out=[];
 for(let i=0;i<26;i++)for(let j=0;j<26;j++){const r=dirs[i],q=dirs[j];if(r.type==="C"&&q.type==="B")continue;
   const ys=fresh(q),Y=ys.map(b=>P[b]),V=scale(2n,sub(Y[1],Y[0])),W=scale(2n,sub(Y[2],Y[0])),h0=V[0]*W[1]-V[1]*W[0];
   if(!h0)return null;
   for(let k=0;k<6;k++){const xs=perms[k].map(a=>fresh(r)[a]);if(xs.every((x,t)=>x===ys[t]))continue;
     const key=i+"/"+j+"/"+k;
     function residual(X,D){
       const dh=D*D,h=h0*dh,rs=xs.map(a=>norm(sub(X,scale(D,P[a]))));
       const l=dh*(norm(Y[1])-norm(Y[0]))+rs[0]-rs[1],m=dh*(norm(Y[2])-norm(Y[0]))+rs[0]-rs[2];
       const n=[l*W[1]-m*V[1],V[0]*m-W[0]*l],d2=b=>norm(sub(n,scale(h,P[b])));
       const f=dh*d2(ys[0])-h*h*rs[0];
       const g=q.type==="B"?dh*(d2(q.i)-d2(q.j)):dh*(d2(q.o)-h*h*R[q.a]);
       return [f,g,h*h];
     }
     if(r.type==="B"){
       const m=sum(P[r.i],P[r.j]),l=scale(2n,J(sub(P[r.j],P[r.i])));
       const z=residual(m,2n),a=residual(sum(m,l),2n),b=residual(sub(m,l),2n);
       const F=[0,1].map(w=>[a[w]+b[w]-2n*z[w],a[w]-b[w],2n*z[w]]);
       const [U,V]=F,delta=U[0]*V[1]-V[0]*U[1],eps=U[0]*V[2]-V[0]*U[2];
       let pass=false,why="";
       if(delta!==0n||eps!==0n){pass=true;why="linear-combination";}
       else if(q.type==="B"&&(V[1]!==0n||V[2]!==0n)){pass=true;why="linear-bisector";}
       else for(const [A,B,C] of F){if(A!==0n&&good(B*B-4n*A*C)){pass=true;why="dyadic-line";break;}}
       out.push({key,pass,why});
     }else{
       function at(X){const [f,g,h]=residual(X,1n);return f-g+h*(sq(X,P[r.o])-R[r.a]);}
       const c=at([0n,0n]),x=at([1n,0n])-c,y=at([0n,1n])-c,L=x*P[r.o][0]+y*P[r.o][1]+c;
       const dis=(x*x+y*y)*R[r.a]-L*L;out.push({key,pass:(x!==0n||y!==0n)&&good(dis),why:"dyadic-circle"});
     }
   }
 }
 return out;
}
const exceptional=(missing)=>{const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],bad=new Set(missing);const N=156,edges=Array.from({length:N},()=>new Set());const params=(i,j)=>{const p=perms[i%6],q=perms[j%6];return perms.findIndex(k=>k.every((v,t)=>p[v]===q[t]));};for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){let a=Math.floor(i/6),b=Math.floor(j/6),directions=[];if(a<6||b>=6)directions.push([a,b,params(i,j)]);if(b<6||a>=6)directions.push([b,a,params(j,i)]);const possible=directions.every(r=>bad.has(r.join('/')));if(possible){edges[i].add(j);edges[j].add(i);}}let best=[],cliques=0;function walk(C,Q){cliques++;if(C.length>best.length)best=C.slice();for(let t=0;t<Q.length;t++)walk([...C,Q[t]],Q.slice(t+1).filter(v=>edges[Q[t]].has(v)));}walk([],Array.from({length:N},(_,i)=>i));return {sites:N,undirectedEdges:edges.reduce((a,s)=>a+s.size,0)/2,allCliques:cliques,max:best.length,example:best};};
const assert=require("node:assert/strict"),fs=require("node:fs"),receipt=JSON.parse(fs.readFileSync("one-equality-dyadic-catalogue.json","utf8"));
for(let i=0;i<2;i++){
  const F=receipt.fixed[i],raw=genericFourSpecialization(F.p,F.points);
  assert.equal(raw.tangent,0);assert.deepEqual(raw.defects,[]);assert.equal(raw.coreBranches,F.coreBranches);
  assert.deepEqual(maximalThreeLabelExtension(raw.allGroups),F.counts);
  const gener=variableFourSpecialization(F.p,F.points);assert.equal(gener.max,1);
  const labels=new Set(),good=new Set(),s=receipt.sweep[i];
  for(const row of s.samples){
    const out=genericObserverTypes(row.P.map(v=>v.map(BigInt)));assert(out);
    for(const g of out){labels.add(g.key);if(g.pass)good.add(g.key);}
  }
  const missing=[...labels].filter(k=>!good.has(k));assert.equal(labels.size,3192);
  assert.deepEqual(new Set(missing),new Set(s.missing));assert.deepEqual(exceptional(missing),receipt.graphs[i]);
  console.log(JSON.stringify({type:s.type,fixed:F.counts.descriptions,certifiedTypes:good.size,variable:exceptional(missing).max}));
}
