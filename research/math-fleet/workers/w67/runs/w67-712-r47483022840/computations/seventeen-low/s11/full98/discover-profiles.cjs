'use strict';
function sixGeometry(){let P=[],T=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){P.push((1<<i)|(1<<j));for(let k=j+1;k<6;k++)T.push((1<<i)|(1<<j)|(1<<k));}let ixP=new Map(P.map((v,i)=>[v,i])),ixT=new Map(T.map((v,i)=>[v,i])),pc=new Uint8Array(1<<20),tau=new Uint8Array(1<<20),mt=T.map(q=>P.reduce((a,p,i)=>(q&p)===p?a|1<<i:a,0)),hf=P.map(q=>T.reduce((a,t,i)=>(q&t)===q?a|1<<i:a,0)),tri=new Int32Array(1<<15),quad=[];
for(let i=1;i<pc.length;i++){let b=i&-i,j=31-Math.clz32(b);pc[i]=pc[i^b]+1;let v=99;for(let t=mt[j];t;t&=t-1)v=Math.min(v,tau[i&~hf[31-Math.clz32(t&-t)]]);tau[i]=v+1;}
for(let q=0;q<64;q++)if(pc[q]===4)quad.push(T.reduce((a,t,i)=>(q&t)===t?a|1<<i:a,0));for(let u=0;u<1<<15;u++)for(let j=0;j<20;j++)if((u&mt[j])===mt[j])tri[u]|=1<<j;
let perms=[];function walk(q,sel,v){if(q===6){let trans=m=>{let z=0;for(let i=0;i<6;i++)if(m>>i&1)z|=1<<v[i];return z;};const ax=P.map(p=>ixP.get(trans(p))),tx=T.map(t=>ixT.get(trans(t)));perms.push({ax,tx});return;}for(let i=0;i<6;i++)if(!(sel>>i&1))walk(q+1,sel|1<<i,v.concat(i));}walk(0,0,[]);function apply(map,n){let z=0;for(;n;n&=n-1)z|=1<<map[31-Math.clz32(n&-n)];return z;}
const shapes={};for(let fCount=6;fCount<=14;fCount++){let seen=new Uint8Array(1<<20),rows=[];for(let h=0;h<pc.length;h++)if(pc[h]===fCount&&!seen[h]&&!quad.some(q=>(h&q)===q)){let stab=[];for(let p=0;p<720;p++){let im=apply(perms[p].tx,h);seen[im]=1;if(im===h)stab.push(p);}rows.push({f:h,stab});}shapes[fCount]=rows;}
return{P,T,pc,tau,tri,mt,hf,quad,perms,apply,shapes};}
function sixBoundary(g,F,K){const {pc,tri,shapes,perms,apply}=g;const full=(1<<15)-1,out=[];for(let s of shapes[F]){let small=g.tau[s.f];if(2*small>K)continue;let cov=[];for(let a=0;a<=full;a++)if(pc[a]+small<=K&&!(s.f&tri[full^a]))cov.push(a);let seen=new Set;for(let x=0;x<cov.length;x++)for(let j=x;j<cov.length;j++){let a=cov[x],b=cov[j];if(pc[a]+pc[b]!==K)continue;const key=(a<<15)|b;if(seen.has(key))continue;out.push({f:s.f,a,b});for(let p of s.stab){let x=apply(perms[p].ax,a),y=apply(perms[p].ax,b);seen.add((Math.min(x,y)<<15)|Math.max(x,y));}}}return out;}
function sixLinear(g,b,K,I,D) {
 const J=47-K-I,df=g.pc[b.f],E0=104+K-D-df,F2=106+2*K-I-D-3*df,delta=K-3-I-2*D,n=1<<15;
 const cap=g.P.map((p,i)=>8+(b.a>>i&1)+(b.b>>i&1)-g.pc[b.f&g.hf[i]]);
 const V=Array.from({length:6},(_,o)=>g.P.reduce((a,p,i)=>a+((p>>o&1)?(b.a>>i&1)+(b.b>>i&1):0),0));
 const B=V.map((v,o)=>v-12+cap.reduce((a,c,i)=>a+((g.P[i]>>o&1)?c:0),0));
 const solid=V.map((v,o)=>{let df=g.T.reduce((a,t,i)=>a+((b.f>>i&1)&&(t>>o&1)?1:0),0),target=30+df-v-delta;let m=0;for(let c=0;c<=11;c++)if(55-c*(c-1)/2+I>=target)m=c;return m;});
 const bounds=[11,J,...cap,...B.map(v=>55-v),...B.map(v=>22+v+delta),...solid,2*I+delta];
 const att=Array.from({length:64},(_,m)=>g.P.reduce((a,p,i)=>p&m?a|(1<<i):a,0));
 const low=new Uint8Array(n).fill(99),hh=Array.from({length:6},()=>new Uint8Array(n).fill(99)),hi=Array.from({length:6},()=>new Uint8Array(n));
 for(let a=0;a<64;a++)for(let c=0;c<64;c++){let h=g.pc[a]+g.pc[c];if(h>4)continue;let m=(att[a]|b.a)&(att[c]|b.b);low[m]=Math.min(low[m],h);for(let o=0;o<6;o++){let v=(a>>o&1)+(c>>o&1);hh[o][m]=Math.min(hh[o][m],v);hi[o][m]=Math.max(hi[o][m],v);}}
 for(let j=0;j<15;j++){let bit=1<<j;for(let m=0;m<n;m++)if(!(m&bit)){let w=m|bit;low[m]=Math.min(low[m],low[w]);for(let o=0;o<6;o++){hh[o][m]=Math.min(hh[o][m],hh[o][w]);hi[o][m]=Math.max(hi[o][m],hi[o][w]);}}}
 let all=[];for(let m=0;m<n;m++)if(low[m]<=4&&!(b.f&g.tri[m])){let k=g.pc[m],p=g.P.map((_,i)=>m>>i&1),ds=V.map((_,o)=>g.P.reduce((a,v,i)=>a+((v>>o&1)?p[i]:0),0));
 let a=[1,low[m],...p,...ds.map((d,o)=>5-d+hh[o][m]),...ds.map((d,o)=>2+d-hi[o][m]),...hi.map(v=>+(v[m]===0)),Math.max(0,E0-94-k)];
 if(a.every((v,i)=>v<=bounds[i]))all.push({m,k,a});}
 return{all,bounds,F2};
}

function sixGroups(g,b,K,I,D,linear,solver) {
 const base=linear(g,b,K,I,D),pr=solver(base.all,base.bounds,s=>s.k),slack=pr.top-pr.scale*base.F2;if(slack<0)return{cut:true,prices:pr.y,upper:pr.top/pr.scale};
 const J=47-K-I,E0=104+K-D-g.pc[b.f],A=Array.from({length:64},(_,m)=>g.P.reduce((a,p,i)=>p&m?a|1<<i:a,0));
 const bl=new Map(base.all.map(s=>[s.m,s])),M=[];const yy=pr.y,nc=base.bounds.length;
 const bits=Array.from({length:1<<15},(_,m)=>null);
 for(let m=0;m<1<<15;m++)if(bl.has(m)){const bit=g.P.map((_,i)=>m>>i&1),degree=Array.from({length:6},(_,o)=>bit.reduce((a,v,i)=>a+v*((g.P[i]>>o)&1),0)),k=g.pc[m],fixed=[1,0,...bit,...degree.map(v=>5-v),...degree.map(v=>2+v),0,0,0,0,0,0,Math.max(0,E0-94-k)],p0=yy.reduce((a,y,i)=>a+y*fixed[i],0)-pr.scale*k;bits[m]={k,fixed,p0};}
 for(let a=0;a<64;a++)for(let c=0;c<64;c++){const h=g.pc[a]+g.pc[c];if(h>4)continue;let u=(A[a]|b.a)&(A[c]|b.b),gaps=new Map;
 const hh=Array.from({length:6},(_,i)=>(a>>i&1)+(c>>i&1)),ind=hh.map(q=>+(q===0));let risk=h*yy[1];
 for(let i=0;i<6;i++)risk+=hh[i]*(yy[17+i]-yy[23+i])+ind[i]*yy[29+i];
 for(let m=u;;m=(m-1)&u){let s=bits[m];if(s){let gap=risk+s.p0;if(gap<0)throw Error('negative actual gap');if(gap<=slack){
 let q=gaps.get(s.k);if(!q){q={a,c,h,k:s.k,meet:m,mn:s.fixed.slice(),gap,ct:0};gaps.set(s.k,q);}else{q.meet&=m;for(let j=2;j<29;j++)q.mn[j]=Math.min(q.mn[j],s.fixed[j]);q.gap=Math.min(q.gap,gap);}q.ct++;
 }}if(m===0)break;}
 for(let q of gaps.values()){q.mn[1]=h;for(let j=0;j<6;j++){q.mn[17+j]+=hh[j];q.mn[23+j]-=hh[j];q.mn[29+j]=ind[j];}M.push(q);}}
 return{groups:M,slack,base,price:pr};
}

function sixScore(z,G,K,I,D,F,dualWithWitness,steps=32){
 if(z.cut)return{method:'F2',upper:z.upper};const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack]);for(let s of z.groups){let cost=s.mn.concat([top-s.k,4-s.h,s.gap]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length});}
 const n=L.length,cache=new Map,bitIndex=u=>31-Math.clz32(u&-u);
 function comp(m){if(cache.has(m))return cache.get(m);const score=new Uint8Array(64),adj=Array(6).fill(0);for(let j=0;j<15;j++)if(m>>j&1){let p=G.P[j],a=bitIndex(p),b=bitIndex(p&(p-1));adj[a]|=1<<b;adj[b]|=1<<a;}for(let s=1;s<64;s++){let x=bitIndex(s),q=s&(s-1);score[s]=Math.max(score[q],1+score[q&~adj[x]]);}cache.set(m,score);return score;}
 function W(u,v){let dd=comp(u.m&v.m),mx=Math.max(dd[u.x|v.x],dd[u.y|v.y]);return I&&u.h<=3&&v.h<=3?Math.max(mx,dd[63]-3):mx;}
 if(n===0)return {method:'no_states'};
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);const tried=new Set(),duals=[];
 for(let it=0;;it++){
  let whole=dualWithWitness(L,limit,s=>caps[s.id]),upper=Math.floor((Math.floor(whole.top/whole.scale)+6*g.I)/2);
  if(upper<F1||it===steps)return{method:upper<F1?'star':'pending',F1,upper,n,duals,final_dual:whole.y};
  let s=whole.positive.filter(p=>!tried.has(p[0])).sort((a,b)=>b[1]-a[1])[0];
  if(!s){let occ=[...L].filter(x=>!tried.has(x.id)).sort((a,b)=>caps[b.id]-caps[a.id]);if(!occ.length)return{method:'pending',F1,upper,n,duals,final_dual:whole.y};s=[occ[0].id,1];}
  let ix=s[0],z=L[ix],cap=limit.map((v,i)=>v-z.a[i]);tried.add(ix);const local=dualWithWitness(L,cap,s=>wt[ix*n+s.id]);
  let y=local.y,den=local.scale;
  duals.push({anchor:ix,y});
  let expenses=Float64Array.from(L,u=>u.a.reduce((a,v,i)=>a+v*y[i],0)),wholePrice=limit.reduce((a,v,i)=>a+v*y[i],0);
  if(!Number.isSafeInteger(wholePrice)||wholePrice>=2**30||expenses.some(e=>e<0))throw Error('integer range');
  const order=Array.from({length:n},(_,j)=>j).sort((a,b)=>expenses[a]-expenses[b]);for(let i=0;i<n;i++){let adj=-y[0];for(let k=0;k<n;k++){let j=order[k];if(maxW[i]*den-expenses[j]<=adj)break;adj=Math.max(adj,den*wt[i*n+j]-expenses[j]);}let z=Math.floor((wholePrice-expenses[i]+10*adj)/den);caps[i]=Math.max(0,Math.min(z,caps[i]));}
 }
}


function dualWithWitness(all,bounds,objective,scale=10000){let nr=bounds.length,n=all.length;const rows=bounds.map((v,i)=>Float64Array.from([...all.map(s=>s.a[i]),...bounds.map((_,j)=>+(i===j)),v]));const obj=Float64Array.from([...all.map(s=>-objective(s)),...bounds.map(()=>0),0]);let last=n+nr;let basis=bounds.map((_,i)=>n+i); for(let it=0;;it++){if(it>3000)throw Error('simplex iterations');let k=-1,mn=-1e-8;for(let c=0;c<last;c++)if(obj[c]<mn){k=c;mn=obj[c];}if(k<0)break;let r=-1,sm=Infinity;
for(let i=0;i<nr;i++)if(rows[i][k]>1e-8){let z=rows[i][last]/rows[i][k];if(z<sm-1e-9){sm=z;r=i;}}if(r<0)throw Error('unbounded');
basis[r]=k;const v=rows[r],d=v[k];for(let j=0;j<=last;j++)v[j]/=d;for(let row of [...rows,obj])if(row!==v){let z=row[k];if(Math.abs(z)>1e-12)for(let j=0;j<=last;j++)row[j]-=z*v[j];}}

let y=Array.from(obj.slice(n,last),q=>Math.max(0,Math.round(q*scale)));for(let s of all){let z=s.a.reduce((a,c,i)=>a+c*y[i],0);if(z<objective(s)*scale)y[0]+=objective(s)*scale-z;}if(y.some(z=>!Number.isSafeInteger(z)))throw Error("invalid dual");const positive=basis.map((z,i)=>[z,rows[i][last]]).filter(x=>x[0]<n&&x[1]>1e-7);return{positive,scale,y,top:y.reduce((a,z,i)=>a+z*bounds[i],0)};}


const listed=[[12,8,2,0],[12,8,2,1],[12,9,3,0],[13,10,3,0],[13,10,3,1],[13,11,4,0],[14,12,4,0],[14,12,4,1],[14,13,5,0]];
function cases98(g){let rows=[];for(let [F,K,D,I] of listed){let b=sixBoundary(g,F,K);for(let i=0;i<b.length;i++)rows.push({F,K,D,I,i,b:b[i]});}return rows;}
function run98(g,row,limit=32){let {F,K,D,I,b}=row,z=sixGroups(g,b,K,I,D,sixLinear,dualWithWitness);if(z.cut)return{row:{F,K,D,I,i:row.i},primary:z.prices,method:'F2',upper:z.upper};
if(z.groups.length>7000)return{row:{F,K,D,I,i:row.i},primary:z.price.y,method:'hold_memory',groups:z.groups.length};let o=sixScore(z,g,K,I,D,F,dualWithWitness,limit);return{row:{F,K,D,I,i:row.i},primary:z.price.y,...o};}
function sixthEpoch(z,G,K,I,D,F,dualWithWitness,prior,steps=8){
 if(z.cut)return{method:'F2',upper:z.upper};const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],Delta=K-3-I-2*D,limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack,Delta+6*I]);for(let s of z.groups){let key=(s.a*64+s.c)*16+s.k,last=prior===null?60:prior.get(key);if(last===undefined)continue;let debt=Math.max(0,48+s.h-2*s.k-last),blank=Math.min(I,4-s.h),can=3*blank+Math.min(Delta,4-s.h-blank);if(debt>can)continue;let cost=s.mn.concat([top-s.k,4-s.h,s.gap,debt]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length,last,key});}
 const n=L.length,cache=new Map,bitIndex=u=>31-Math.clz32(u&-u);
 function comp(m){if(cache.has(m))return cache.get(m);const score=new Uint8Array(64),adj=Array(6).fill(0);for(let j=0;j<15;j++)if(m>>j&1){let p=G.P[j],a=bitIndex(p),b=bitIndex(p&(p-1));adj[a]|=1<<b;adj[b]|=1<<a;}for(let s=1;s<64;s++){let x=bitIndex(s),q=s&(s-1);score[s]=Math.max(score[q],1+score[q&~adj[x]]);}cache.set(m,score);return score;}
 function W(u,v){let dd=comp(u.m&v.m),mx=Math.max(dd[u.x|v.x],dd[u.y|v.y]);return I&&u.h<=3&&v.h<=3?Math.max(mx,dd[63]-3):mx;}
 if(n===0)return {method:'no_states'};
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);for(let i=0;i<n;i++)caps[i]=Math.min(caps[i],L[i].last);const tried=new Set(),duals=[];
 for(let it=0;;it++){
  let whole=dualWithWitness(L,limit,s=>caps[s.id]),upper=Math.floor((Math.floor(whole.top/whole.scale)+6*g.I)/2);
  if(upper<F1||it===steps)return{method:upper<F1?'star':'pending',F1,upper,n,duals,final_dual:whole.y,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};
  let s=whole.positive.filter(p=>!tried.has(p[0])).sort((a,b)=>b[1]-a[1])[0];
  if(!s){let occ=[...L].filter(x=>!tried.has(x.id)).sort((a,b)=>caps[b.id]-caps[a.id]);if(!occ.length)return{method:'pending',F1,upper,n,duals,final_dual:whole.y,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};s=[occ[0].id,1];}
  let ix=s[0],z=L[ix],cap=limit.map((v,i)=>v-z.a[i]);tried.add(ix);const local=dualWithWitness(L,cap,s=>wt[ix*n+s.id]);
  let y=local.y,den=local.scale;
  duals.push({anchor:ix,y});
  let expenses=Float64Array.from(L,u=>u.a.reduce((a,v,i)=>a+v*y[i],0)),wholePrice=limit.reduce((a,v,i)=>a+v*y[i],0);
  if(!Number.isSafeInteger(wholePrice)||wholePrice>=2**30||expenses.some(e=>e<0))throw Error('integer range');
  const order=Array.from({length:n},(_,j)=>j).sort((a,b)=>expenses[a]-expenses[b]);for(let i=0;i<n;i++){let adj=-y[0];for(let k=0;k<n;k++){let j=order[k];if(maxW[i]*den-expenses[j]<=adj)break;adj=Math.max(adj,den*wt[i*n+j]-expenses[j]);}let z=Math.floor((wholePrice-expenses[i]+10*adj)/den);caps[i]=Math.max(0,Math.min(z,caps[i]));}
 }
}


function discoverEpoch(G,c,ordinal,steps=[10,5,5,5,5,5,5,5]){const z=sixGroups(G,c.b,c.K,c.I,c.D,sixLinear,dualWithWitness),row={F:c.F,K:c.K,D:c.D,I:c.I,i:c.i};if(z.cut)return {simple:{row,primary:z.prices,method:'F2',upper:z.upper}};if(z.groups.length>7000)return {held:{row,groups:z.groups.length}};let prior=null,stages=[];for(const step of steps){const raw=sixthEpoch(z,G,c.K,c.I,c.D,c.F,dualWithWitness,prior,step);prior=raw.next;delete raw.next;stages.push(raw);if(raw.method!=='pending')break;}return {schema:'w67-s11-boundary-epoch-v1',global:ordinal,row,primary:z.price.y,epochs:stages};}
function exactGroups(g,b,K,I,D,linear,solver) {
 const base=linear(g,b,K,I,D),pr=solver(base.all,base.bounds,s=>s.k),slack=pr.top-pr.scale*base.F2;if(slack<0)return{cut:true,prices:pr.y,upper:pr.top/pr.scale};
 const J=47-K-I,E0=104+K-D-g.pc[b.f],A=Array.from({length:64},(_,m)=>g.P.reduce((a,p,i)=>p&m?a|1<<i:a,0));
 const bl=new Map(base.all.map(s=>[s.m,s])),M=[];const yy=pr.y,nc=base.bounds.length;
 const bits=Array.from({length:1<<15},(_,m)=>null);
 for(let m=0;m<1<<15;m++)if(bl.has(m)){const bit=g.P.map((_,i)=>m>>i&1),degree=Array.from({length:6},(_,o)=>bit.reduce((a,v,i)=>a+v*((g.P[i]>>o)&1),0)),k=g.pc[m],fixed=[1,0,...bit,...degree.map(v=>5-v),...degree.map(v=>2+v),0,0,0,0,0,0,Math.max(0,E0-94-k)],p0=yy.reduce((a,y,i)=>a+y*fixed[i],0)-pr.scale*k;bits[m]={k,fixed,p0};}
 for(let a=0;a<64;a++)for(let c=0;c<64;c++){const h=g.pc[a]+g.pc[c];if(h>4)continue;let u=(A[a]|b.a)&(A[c]|b.b),gaps=new Map;
 const hh=Array.from({length:6},(_,i)=>(a>>i&1)+(c>>i&1)),ind=hh.map(q=>+(q===0));let risk=h*yy[1];
 for(let i=0;i<6;i++)risk+=hh[i]*(yy[17+i]-yy[23+i])+ind[i]*yy[29+i];
 for(let m=u;;m=(m-1)&u){let s=bits[m];if(s){let gap=risk+s.p0;if(gap<0)throw Error('negative actual gap');if(gap<=slack){
 let q=gaps.get(s.k);if(!q){q={a,c,h,k:s.k,meet:m,mn:s.fixed.slice(),gap,ct:0,masks:[]};gaps.set(s.k,q);}else{q.meet&=m;for(let j=2;j<29;j++)q.mn[j]=Math.min(q.mn[j],s.fixed[j]);q.gap=Math.min(q.gap,gap);}q.ct++;q.masks.push(m);
 }}if(m===0)break;}
 for(let q of gaps.values()){q.mn[1]=h;for(let j=0;j<6;j++){q.mn[17+j]+=hh[j];q.mn[23+j]-=hh[j];q.mn[29+j]=ind[j];}M.push(q);}}
 return{groups:M,slack,base,price:pr};
}


function exactEpoch(z,G,K,I,D,F,dualWithWitness,prior,steps=8){
 if(z.cut)return{method:'F2',upper:z.upper};const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],Delta=K-3-I-2*D,limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack,Delta+6*I]);for(let s of z.groups){let key=(s.a*64+s.c)*16+s.k,last=prior===null?60:prior.get(key);if(last===undefined)continue;let debt=Math.max(0,48+s.h-2*s.k-last),blank=Math.min(I,4-s.h),can=3*blank+Math.min(Delta,4-s.h-blank);if(debt>can)continue;let cost=s.mn.concat([top-s.k,4-s.h,s.gap,debt]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length,last,key});}
 const n=L.length,induced=Array.from({length:64},(_,s)=>G.P.reduce((a,p,i)=>(p&s)===p?a|(1<<i):a,0)),choices=Array.from({length:64},(_,s)=>Array.from({length:64},(_,x)=>x).filter(x=>(s&x)===x).sort((x,y)=>G.pc[y]-G.pc[x]));const dict=new Map(),byKey=new Map(z.groups.map(s=>[(s.a*64+s.c)*16+s.k,s]));for(const u of L){const ms=byKey.get(u.key).masks;const id=ms.join(',');let packed=dict.get(id);if(!packed){let avoid=new Uint32Array(1024);for(const m of ms){const comp=32767^m;for(let t=comp;;t=(t-1)&comp){avoid[t>>>5]|=1<<(t&31);if(!t)break;}}packed={ms,avoid};dict.set(id,packed);}u.full=packed;}
 function W(u,v){const meet=u.m&v.m,short=u.full.ms.length<=v.full.ms.length?u.full:v.full,long=short===u.full?v.full:u.full;function maxInside(s,best,discount){for(const q of choices[s]){let score=G.pc[q]-discount;if(score<=best)break;const e=induced[q];if(meet&e)continue;for(const m of short.ms){const restriction=m&e;if((long.avoid[restriction>>>5]>>>(restriction&31))&1)return score;}}return best;}let w=maxInside(u.x|v.x,0,0);w=maxInside(u.y|v.y,w,0);return I&&u.h<=3&&v.h<=3?maxInside(63,w,3):w;}
 if(n===0)return {method:'no_states'};
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);for(let i=0;i<n;i++)caps[i]=Math.min(caps[i],L[i].last);const tried=new Set(),duals=[];
 for(let it=0;;it++){
  let whole=dualWithWitness(L,limit,s=>caps[s.id]),upper=Math.floor((Math.floor(whole.top/whole.scale)+6*g.I)/2);
  if(upper<F1||it===steps)return{method:upper<F1?'star':'pending',F1,upper,n,duals,final_dual:whole.y,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};
  let s=whole.positive.filter(p=>!tried.has(p[0])).sort((a,b)=>b[1]-a[1])[0];
  if(!s){let occ=[...L].filter(x=>!tried.has(x.id)).sort((a,b)=>caps[b.id]-caps[a.id]);if(!occ.length)return{method:'pending',F1,upper,n,duals,final_dual:whole.y,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};s=[occ[0].id,1];}
  let ix=s[0],z=L[ix],cap=limit.map((v,i)=>v-z.a[i]);tried.add(ix);const local=dualWithWitness(L,cap,s=>wt[ix*n+s.id]);
  let y=local.y,den=local.scale;
  duals.push({anchor:ix,y});
  let expenses=Float64Array.from(L,u=>u.a.reduce((a,v,i)=>a+v*y[i],0)),wholePrice=limit.reduce((a,v,i)=>a+v*y[i],0);
  if(!Number.isSafeInteger(wholePrice)||wholePrice>=2**30||expenses.some(e=>e<0))throw Error('integer range');
  const order=Array.from({length:n},(_,j)=>j).sort((a,b)=>expenses[a]-expenses[b]);for(let i=0;i<n;i++){let adj=-y[0];for(let k=0;k<n;k++){let j=order[k];if(maxW[i]*den-expenses[j]<=adj)break;adj=Math.max(adj,den*wt[i*n+j]-expenses[j]);}let z=Math.floor((wholePrice-expenses[i]+10*adj)/den);caps[i]=Math.max(0,Math.min(z,caps[i]));}
 }
}


function jointRow(G,c,num,steps=[14,8,8,8,8,10,10,10,10,20,20,20]){const z=exactGroups(G,c.b,c.K,c.I,c.D,sixLinear,dualWithWitness),row={F:c.F,K:c.K,D:c.D,I:c.I,i:c.i};if(z.cut)return {schema:'w67-s11-unified-link-v1',num,row,primary:z.prices,mode:'F2',upper:z.upper};if(z.groups.length>7200)return {schema:'w67-s11-unified-link-v1',num,row,primary:z.price.y,mode:'large',groups:z.groups.length};let prior=null,epochs=[];for(const st of steps){const t=exactEpoch(z,G,c.K,c.I,c.D,c.F,dualWithWitness,prior,st);prior=t.next;delete t.next;epochs.push(t);if(t.method!=='pending')break;}return {schema:'w67-s11-unified-link-v1',num,row,primary:z.price.y,mode:'stars',epochs};}
function scalarProfile(E,F,K,D,I){const delta=K-3-I-2*D;return Number.isInteger(E)&&[F,K,D,I].every(Number.isInteger)&&E>=98&&E<=102&&F>=6&&F<=14&&K>=0&&K<=30&&D>=0&&D<=11&&I>=0&&I<=47-K&&delta>=0&&11-D-delta>=0&&E===104+K-D-F;}
function profileDiscovery(G,E,F,K,D,I,first,stop){if(!scalarProfile(E,F,K,D,I))throw Error('inadmissible scalar data');const b=sixBoundary(G,F,K);if(!Number.isInteger(first)||!Number.isInteger(stop)||first<0||stop>b.length||stop<=first)throw Error('invalid profile window');const rows=[];for(let i=first;i<stop;i++)rows.push(jointRow(G,{F,K,D,I,i,b:b[i]},i));return {schema:'w67-s11-refined-profile-v1',E,F,K,D,I,first,stop,cohort:b.length,rows};}
if(require.main===module){const fs=require('node:fs'),[path,...a]=process.argv.slice(2);fs.writeFileSync(path,JSON.stringify(profileDiscovery(sixGeometry(),...a.map(Number)))+'\n');}
