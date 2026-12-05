'use strict';
function sixGeometry(){let P=[],T=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){P.push((1<<i)|(1<<j));for(let k=j+1;k<6;k++)T.push((1<<i)|(1<<j)|(1<<k));}let ixP=new Map(P.map((v,i)=>[v,i])),ixT=new Map(T.map((v,i)=>[v,i])),pc=new Uint8Array(1<<20),tau=new Uint8Array(1<<20),mt=T.map(q=>P.reduce((a,p,i)=>(q&p)===p?a|1<<i:a,0)),hf=P.map(q=>T.reduce((a,t,i)=>(q&t)===q?a|1<<i:a,0)),tri=new Int32Array(1<<15),quad=[];
for(let i=1;i<pc.length;i++){let b=i&-i,j=31-Math.clz32(b);pc[i]=pc[i^b]+1;let v=99;for(let t=mt[j];t;t&=t-1)v=Math.min(v,tau[i&~hf[31-Math.clz32(t&-t)]]);tau[i]=v+1;}
for(let q=0;q<64;q++)if(pc[q]===4)quad.push(T.reduce((a,t,i)=>(q&t)===t?a|1<<i:a,0));for(let u=0;u<1<<15;u++)for(let j=0;j<20;j++)if((u&mt[j])===mt[j])tri[u]|=1<<j;
let perms=[];function walk(q,sel,v){if(q===6){let trans=m=>{let z=0;for(let i=0;i<6;i++)if(m>>i&1)z|=1<<v[i];return z;};const ax=P.map(p=>ixP.get(trans(p))),tx=T.map(t=>ixT.get(trans(t)));perms.push({ax,tx});return;}for(let i=0;i<6;i++)if(!(sel>>i&1))walk(q+1,sel|1<<i,v.concat(i));}walk(0,0,[]);function apply(map,n){let z=0;for(;n;n&=n-1)z|=1<<map[31-Math.clz32(n&-n)];return z;}
const shapes={};for(let fCount=12;fCount<=14;fCount++){let seen=new Uint8Array(1<<20),rows=[];for(let h=0;h<pc.length;h++)if(pc[h]===fCount&&!seen[h]&&!quad.some(q=>(h&q)===q)){let stab=[];for(let p=0;p<720;p++){let im=apply(perms[p].tx,h);seen[im]=1;if(im===h)stab.push(p);}rows.push({f:h,stab});}shapes[fCount]=rows;}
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
function checkedPrimary(vector){
 return function(all,bounds,objective){if(!Array.isArray(vector)||vector.length!==bounds.length||vector.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid primary vector');for(let s of all)if(dot(s.a,vector)<10000*objective(s))throw Error('unpaid state');return{scale:10000,top:dot(bounds,vector),y:vector};};
}
function dot(a,b){if(a.length!==b.length)throw Error('inconsistent dimensions');let s=0;for(let i=0;i<a.length;i++)s+=a[i]*b[i];if(!Number.isSafeInteger(s))throw Error('unsafe integer');return s;}
function verifyEpoch(z,G,K,I,D,F,prior,rec){
 if(z.cut)throw Error('unexpected F2 epoch');const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],Delta=K-3-I-2*D,limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack,Delta+6*I]);for(let s of z.groups){let key=(s.a*64+s.c)*16+s.k,last=prior===null?60:prior.get(key);if(last===undefined)continue;let debt=Math.max(0,48+s.h-2*s.k-last),blank=Math.min(I,4-s.h),can=3*blank+Math.min(Delta,4-s.h-blank);if(debt>can)continue;let cost=s.mn.concat([top-s.k,4-s.h,s.gap,debt]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length,last,key});}
 const n=L.length,cache=new Map,bitIndex=u=>31-Math.clz32(u&-u);
 function comp(m){if(cache.has(m))return cache.get(m);const score=new Uint8Array(64),adj=Array(6).fill(0);for(let j=0;j<15;j++)if(m>>j&1){let p=G.P[j],a=bitIndex(p),b=bitIndex(p&(p-1));adj[a]|=1<<b;adj[b]|=1<<a;}for(let s=1;s<64;s++){let x=bitIndex(s),q=s&(s-1);score[s]=Math.max(score[q],1+score[q&~adj[x]]);}cache.set(m,score);return score;}
 function W(u,v){let dd=comp(u.m&v.m),mx=Math.max(dd[u.x|v.x],dd[u.y|v.y]);return I&&u.h<=3&&v.h<=3?Math.max(mx,dd[63]-3):mx;}
 if(n===0){if(rec.method!=='no_states')throw Error('empty');return {cleared:true};}if(rec.n!==n||rec.F1!==F1)throw Error('invalid epoch sizes');
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);for(let i=0;i<n;i++)caps[i]=Math.min(caps[i],L[i].last);for(const q of rec.duals){const y=q.y,den=10000;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid star dual');let expenses=Float64Array.from(L,u=>dot(u.a,y)),order=Array.from({length:n},(_,i)=>i).sort((a,b)=>expenses[a]-expenses[b]),price=dot(limit,y);for(let i=0;i<n;i++){let corr=-y[0];for(let j of order){if(maxW[i]*den-expenses[j]<=corr)break;corr=Math.max(corr,den*wt[i*n+j]-expenses[j]);}let ub=Math.floor((price-expenses[i]+10*corr)/den);caps[i]=Math.max(0,Math.min(caps[i],ub));}}
 const y=rec.final_dual;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid degree-sum dual');for(let i=0;i<n;i++)if(dot(L[i].a,y)<10000*caps[i])throw Error('insufficient price for degree sum');
 const ub=Math.floor((Math.floor(dot(limit,y)/10000)+6*I)/2);if(ub!==rec.upper||rec.method!==(ub<F1?'star':'pending'))throw Error('incorrect overall bound');return {cleared:ub<F1,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};}
function active(g){let max=Array(16).fill(0),families=0;for(let a=0;a<1<<20;a++){if(g.quad.some(q=>(a&q)===q))continue;families++;max[g.tau[a]]=Math.max(max[g.tau[a]],g.pc[a]);}for(let i=1;i<16;i++)max[i]=Math.max(max[i],max[i-1]);let category=[];for(let f=0;f<=14;f++)for(let K=0;K<=30;K++)for(let I=0;I<=47-K;I++)for(let D=0;D<=11;D++){if(f>max[K>>1]||2*D>K-3-I)continue;let E=104+K-D-f;if(E<98)throw Error('lower bound not attained');if(E===98)category.push([f,K,D,I]);}let cases=[];for(let [F,K,D,I] of category){let group=sixBoundary(g,F,K);for(let i=0;i<group.length;i++)cases.push({F,K,D,I,i,b:group[i]});}return{cases,max,families};}
function replayEpochs(packets){const G=sixGeometry(),p=active(G),seen=new Set(),reports=[];for(const rec of packets){const epochs=rec.epochs??rec.stages;if(rec.schema!=='w67-s11-boundary-epoch-v1'||!Number.isSafeInteger(rec.global)||seen.has(rec.global)||!Array.isArray(epochs)||!epochs.length)throw Error('packet');seen.add(rec.global);let c=p.cases[rec.global];if(!c)throw Error('unknown ordinal');for(let k of ['F','K','D','I','i'])if(rec.row[k]!==c[k])throw Error('wrong profile');let z=sixGroups(G,c.b,c.K,c.I,c.D,sixLinear,checkedPrimary(rec.primary)),old=null,cleared=false;for(let r of epochs){if(cleared)throw Error('data after completed exclusion');let e=verifyEpoch(z,G,c.K,c.I,c.D,c.F,old,r);old=e.next;cleared=e.cleared;}reports.push({global:rec.global,excluded:cleared,upper:epochs.at(-1).upper??null,epochs:epochs.length});}return {boundary_cohort:p.cases.length,rows:reports};}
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

function verifyExact(z,G,K,I,D,F,prior,rec){
 if(z.cut)throw Error('unexpected F2 epoch');const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],Delta=K-3-I-2*D,limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack,Delta+6*I]);for(let s of z.groups){let key=(s.a*64+s.c)*16+s.k,last=prior===null?60:prior.get(key);if(last===undefined)continue;let debt=Math.max(0,48+s.h-2*s.k-last),blank=Math.min(I,4-s.h),can=3*blank+Math.min(Delta,4-s.h-blank);if(debt>can)continue;let cost=s.mn.concat([top-s.k,4-s.h,s.gap,debt]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length,last,key});}
 const n=L.length,coord=Array.from({length:64},(_,q)=>G.P.reduce((sum,e,i)=>((e&q)===e)?sum+(1<<i):sum,0)),opts=Array.from({length:64},(_,q)=>Array.from({length:64},(_,t)=>t).filter(t=>(t&~q)===0).sort((a,b)=>G.pc[b]-G.pc[a])),allByKey=new Map(z.groups.map(u=>[(u.a*64+u.c)*16+u.k,u])),catalogue=new Map();for(const s of L){const u=allByKey.get(s.key),id=JSON.stringify(u.masks);if(!catalogue.has(id))catalogue.set(id,{m:u.masks,cache:new Map()});s.family=catalogue.get(id);}
 function attainable(u,v,restriction){if(!restriction)return true;const x=u.family.m.length<=v.family.m.length?u.family:v.family,y=x===u.family?v.family:u.family;for(const m of x.m){const e=restriction&m;let ok=y.cache.get(e);if(ok===undefined){ok=y.m.some(t=>(t&e)===0);y.cache.set(e,ok);}if(ok)return true;}return false;}
 function W(u,v){let best=0;const classes=[[u.x|v.x,0],[u.y|v.y,0]];if(I&&u.h<=3&&v.h<=3)classes.push([63,3]);for(const [t,penalty] of classes){for(const set of opts[t]){const value=G.pc[set]-penalty;if(value<=best)break;const edges=coord[set];if((edges&u.m&v.m)===0&&attainable(u,v,edges)){best=value;break;}}}return best;}
 if(n===0){if(rec.method!=='no_states')throw Error('empty');return {cleared:true};}if(rec.n!==n||rec.F1!==F1)throw Error('invalid epoch sizes');
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);for(let i=0;i<n;i++)caps[i]=Math.min(caps[i],L[i].last);for(const q of rec.duals){const y=q.y,den=10000;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid star dual');let expenses=Float64Array.from(L,u=>dot(u.a,y)),order=Array.from({length:n},(_,i)=>i).sort((a,b)=>expenses[a]-expenses[b]),price=dot(limit,y);for(let i=0;i<n;i++){let corr=-y[0];for(let j of order){if(maxW[i]*den-expenses[j]<=corr)break;corr=Math.max(corr,den*wt[i*n+j]-expenses[j]);}let ub=Math.floor((price-expenses[i]+10*corr)/den);caps[i]=Math.max(0,Math.min(caps[i],ub));}}
 const y=rec.final_dual;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid degree-sum dual');for(let i=0;i<n;i++)if(dot(L[i].a,y)<10000*caps[i])throw Error('insufficient price for degree sum');
 const ub=Math.floor((Math.floor(dot(limit,y)/10000)+6*I)/2);if(ub!==rec.upper||rec.method!==(ub<F1?'star':'pending'))throw Error('incorrect overall bound');return {cleared:ub<F1,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};}
function replayJoint(items){const g=sixGeometry(),cs=active(g).cases,rows=[];for(const [rec,orig] of items){if(rec.schema!=='w67-s11-joint-link-v1'||rec.global!==orig.global||orig.schema!=='w67-s11-boundary-epoch-v1'||!Array.isArray(rec.epochs)||!rec.epochs.length)throw Error('joint header');const c=cs[rec.global];for(const k of ['F','K','I','D','i'])if(c[k]!==orig.row[k])throw Error('wrong boundary');const z=exactGroups(g,c.b,c.K,c.I,c.D,sixLinear,checkedPrimary(orig.primary));let prior=null,excluded=false;for(const e of (orig.epochs??orig.stages)){if(excluded)throw Error('unexpected completed stage');let v=verifyEpoch(z,g,c.K,c.I,c.D,c.F,prior,e);prior=v.next;excluded=v.cleared;}for(const e of rec.epochs){if(excluded)throw Error('data after success');let v=verifyExact(z,g,c.K,c.I,c.D,c.F,prior,e);prior=v.next;excluded=v.cleared;}rows.push({global:rec.global,excluded,upper:rec.epochs.at(-1).upper??null});}return rows;}
function splitGroups(g,b,K,I,D,linear,solver,flags) {
 const base=linear(g,b,K,I,D),pr=solver(base.all,base.bounds,s=>s.k),slack=pr.top-pr.scale*base.F2;if(slack<0)return{cut:true,prices:pr.y,upper:pr.top/pr.scale};
 const J=47-K-I,E0=104+K-D-g.pc[b.f],A=Array.from({length:64},(_,m)=>g.P.reduce((a,p,i)=>p&m?a|1<<i:a,0));
 const bl=new Map(base.all.map(s=>[s.m,s])),M=[];const yy=pr.y,nc=base.bounds.length;
 const bits=Array.from({length:1<<15},(_,m)=>null);
 for(let m=0;m<1<<15;m++)if(bl.has(m)){const bit=g.P.map((_,i)=>m>>i&1),degree=Array.from({length:6},(_,o)=>bit.reduce((a,v,i)=>a+v*((g.P[i]>>o)&1),0)),k=g.pc[m],fixed=[1,0,...bit,...degree.map(v=>5-v),...degree.map(v=>2+v),0,0,0,0,0,0,Math.max(0,E0-94-k)],p0=yy.reduce((a,y,i)=>a+y*fixed[i],0)-pr.scale*k;bits[m]={k,fixed,p0};}
 for(let a=0;a<64;a++)for(let c=0;c<64;c++){const h=g.pc[a]+g.pc[c];if(h>4)continue;let u=(A[a]|b.a)&(A[c]|b.b),gaps=new Map;
 const hh=Array.from({length:6},(_,i)=>(a>>i&1)+(c>>i&1)),ind=hh.map(q=>+(q===0));let risk=h*yy[1];
 for(let i=0;i<6;i++)risk+=hh[i]*(yy[17+i]-yy[23+i])+ind[i]*yy[29+i];
 for(let m=u;;m=(m-1)&u){let s=bits[m];if(s){let gap=risk+s.p0;if(gap<0)throw Error('negative actual gap');if(gap<=slack){
 let tag=0;for(let j=0;j<flags.length;j++)tag|=((m>>flags[j])&1)<<j;let key2=s.k*(1<<flags.length)+tag;let q=gaps.get(key2);if(!q){q={a,c,h,k:s.k,tag,key:((a*64+c)*16+s.k)*(1<<flags.length)+tag,meet:m,mn:s.fixed.slice(),gap,ct:0,masks:[]};gaps.set(key2,q);}else{q.meet&=m;for(let j=2;j<29;j++)q.mn[j]=Math.min(q.mn[j],s.fixed[j]);q.gap=Math.min(q.gap,gap);}q.ct++;q.masks.push(m);
 }}if(m===0)break;}
 for(let q of gaps.values()){q.mn[1]=h;for(let j=0;j<6;j++){q.mn[17+j]+=hh[j];q.mn[23+j]-=hh[j];q.mn[29+j]=ind[j];}M.push(q);}}
 return{groups:M,slack,base,price:pr};
}

function verifySplit(z,G,K,I,D,F,prior,rec){
 if(z.cut)throw Error('unexpected F2 epoch');const g={I},F1=183-3*K+I+2*D+3*F,J=47-K-I,top=Math.max(...z.groups.map(s=>s.k)),L=[],Delta=K-3-I-2*D,limit=z.base.bounds.concat([11*top-z.base.F2,44-J,z.slack,Delta+6*I]);for(let s of z.groups){let key=s.key,last=prior===null?60:prior.get(key);if(last===undefined)continue;let debt=Math.max(0,48+s.h-2*s.k-last),blank=Math.min(I,4-s.h),can=3*blank+Math.min(Delta,4-s.h-blank);if(debt>can)continue;let cost=s.mn.concat([top-s.k,4-s.h,s.gap,debt]);if(cost.every((v,i)=>v<=limit[i]))L.push({x:s.a,y:s.c,m:s.meet,h:s.h,a:cost,id:L.length,last,key});}
 const n=L.length,coord=Array.from({length:64},(_,q)=>G.P.reduce((sum,e,i)=>((e&q)===e)?sum+(1<<i):sum,0)),opts=Array.from({length:64},(_,q)=>Array.from({length:64},(_,t)=>t).filter(t=>(t&~q)===0).sort((a,b)=>G.pc[b]-G.pc[a])),allByKey=new Map(z.groups.map(u=>[u.key,u])),catalogue=new Map();for(const s of L){const u=allByKey.get(s.key),id=JSON.stringify(u.masks);if(!catalogue.has(id))catalogue.set(id,{m:u.masks,cache:new Map()});s.family=catalogue.get(id);}
 function attainable(u,v,restriction){if(!restriction)return true;const x=u.family.m.length<=v.family.m.length?u.family:v.family,y=x===u.family?v.family:u.family;for(const m of x.m){const e=restriction&m;let ok=y.cache.get(e);if(ok===undefined){ok=y.m.some(t=>(t&e)===0);y.cache.set(e,ok);}if(ok)return true;}return false;}
 function W(u,v){let best=0;const classes=[[u.x|v.x,0],[u.y|v.y,0]];if(I&&u.h<=3&&v.h<=3)classes.push([63,3]);for(const [t,penalty] of classes){for(const set of opts[t]){const value=G.pc[set]-penalty;if(value<=best)break;const edges=coord[set];if((edges&u.m&v.m)===0&&attainable(u,v,edges)){best=value;break;}}}return best;}
 if(n===0){if(rec.method!=='no_states')throw Error('empty');return {cleared:true};}if(rec.n!==n||rec.F1!==F1)throw Error('invalid epoch sizes');
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=10*ma;}
 const maxW=Uint8Array.from(caps,v=>v/10);for(let i=0;i<n;i++)caps[i]=Math.min(caps[i],L[i].last);for(const q of rec.duals){const y=q.y,den=10000;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid star dual');let expenses=Float64Array.from(L,u=>dot(u.a,y)),order=Array.from({length:n},(_,i)=>i).sort((a,b)=>expenses[a]-expenses[b]),price=dot(limit,y);for(let i=0;i<n;i++){let corr=-y[0];for(let j of order){if(maxW[i]*den-expenses[j]<=corr)break;corr=Math.max(corr,den*wt[i*n+j]-expenses[j]);}let ub=Math.floor((price-expenses[i]+10*corr)/den);caps[i]=Math.max(0,Math.min(caps[i],ub));}}
 const y=rec.final_dual;if(!Array.isArray(y)||y.length!==limit.length||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid degree-sum dual');for(let i=0;i<n;i++)if(dot(L[i].a,y)<10000*caps[i])throw Error('insufficient price for degree sum');
 const ub=Math.floor((Math.floor(dot(limit,y)/10000)+6*I)/2);if(ub!==rec.upper||rec.method!==(ub<F1?'star':'pending'))throw Error('incorrect overall bound');return {cleared:ub<F1,next:new Map(L.map((s,i)=>[s.key,caps[i]]))};}
function replaySplits(input){const G=sixGeometry(),cs=active(G).cases,rows=[];for(const r of input){if(r.schema!=='w67-s11-flags-v1'||!r.flags.length||r.flags.length>8||new Set(r.flags).size!==r.flags.length||r.flags.some(j=>!Number.isInteger(j)||j<0||j>=15))throw Error('split definition');const c=cs[r.num];if(!c)throw Error('ordinal');for(let key of ['F','K','D','I','i'])if(c[key]!==r.row[key])throw Error('profile');const z=splitGroups(G,c.b,c.K,c.I,c.D,sixLinear,checkedPrimary(r.primary),r.flags);if(z.cut||!r.epochs.length)throw Error('source');let pri=null,ok=false;for(const e of r.epochs){if(ok)throw Error('trailing');let ans=verifySplit(z,G,c.K,c.I,c.D,c.F,pri,e);pri=ans.next;ok=ans.cleared;}rows.push({num:r.num,excluded:ok,upper:r.epochs.at(-1).upper});}return rows;}
if(require.main===module){const fs=require('node:fs');console.log(JSON.stringify(replaySplits(process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f)))),null,2));}
