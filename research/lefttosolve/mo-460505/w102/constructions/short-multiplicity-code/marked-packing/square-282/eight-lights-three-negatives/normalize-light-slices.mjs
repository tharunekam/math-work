function shortFrameClasses(items){const n=729,neg=new Uint16Array(n),ray=new Uint16Array(n),A=new Uint16Array(n*n);for(let a=0;a<n;a++)for(let b=0;b<n;b++)A[a*n+b]=(a%3+b%3)%3+3*A[(a/3|0)*n+(b/3|0)];for(let a=0;a<n;a++){neg[a]=A[a*n+a];ray[a]=Math.min(a,neg[a]);}
const perms=a=>a.length?a.flatMap((v,j)=>perms(a.filter((_,i)=>i!==j)).map(q=>[v,...q])):[[]],ps=perms([0,1,2,3]),classes=[],ci=new Map(),witnesses=[],cache=new Map(),pw=[1,3,9,27,81,243],small=(a,b)=>a-b;
function maps(V,B,w){const out=[];let bestShape=null;for(const s of ps){const blocks=[[s[0],s[1]],[s[2],s[3]]].map(([a,b])=>B.find(p=>p.includes(a)&&p.includes(b)));for(let am=0;am<2;am++)for(let bm=0;bm<2;bm++){
 if(blocks.some(x=>!x))continue;const verts=[],dst=[];for(let k=0;k<2;k++){const [a,b]=s.slice(2*k,2*k+2),marks=blocks[k].filter(t=>t>=4),[u,v]=k?bm?marks.slice().reverse():marks:am?marks.slice().reverse():marks,ids=[a,b,u].map(i=>V[i]);let signs=null;for(let h=0;h<4;h++){const x=[ids[0],h&1?neg[ids[1]]:ids[1],h&2?neg[ids[2]]:ids[2]];if(ray[A[A[x[0]*n+x[1]]*n+x[2]]]===V[v])signs=x;}if(!signs)throw Error('no signed quadrangle frame');verts.push(...signs);dst.push(...pw.slice(3*k,3*k+3));}
 const pre=new Uint16Array(n);let values=[0];for(let i=0;i<6;i++){const vv=verts[i],a=dst[i],prev=values.slice();for(const x of prev)for(const [u,b] of [[vv,a],[neg[vv],2*a]]){const y=A[x*n+u];if(pre[y])throw Error('not invertible');values.push(y);pre[y]=pre[x]+b;}}if(new Set(values).size!==729)throw Error('no six-frame');for(let sign=0;sign<2;sign++){const f=t=>{let a=pre[t];return sign?a%27+27*neg[a/27|0]:a;},im=V.map(t=>ray[f(t)]),pts=[4,1,2,3,5].flatMap(t=>im.filter((_,i)=>w[i]===t).sort(small)),labels=im.map(x=>pts.indexOf(x)),bb=B.map(b=>b.map(i=>labels[i]).sort(small)).sort((a,b)=>a.join(',').localeCompare(b.join(','))),key=JSON.stringify([pts,bb]);if(bestShape!==null&&key>bestShape)continue;if(key!==bestShape){out.length=0;bestShape=key;}out.push({key,pts,bb,labels,linear:pw.map(f)});}
 }}return out;}
for(const it of items){const {V,B,w,E,origin}=it,ck=JSON.stringify([V,B,w]);if(!cache.has(ck))cache.set(ck,maps(V,B,w));let best=null,top=null,edges;for(const m of cache.get(ck)){const ee=E.map(e=>e.map(i=>m.labels[i]).sort(small)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),k=m.key+JSON.stringify(ee);if(best===null||k<best){best=k;top=m;edges=ee;}}if(!ci.has(best)){ci.set(best,classes.length);const sat=[0,1,2,3];classes.push({V:top.pts,B:top.bb,sat,E:edges,multiplicity:0});}let idx=ci.get(best);classes[idx].multiplicity++;witnesses.push({origin,idx,linear:top.linear});}return {classes,witnesses};}
function prepare(source,selected){
 const input=source.trim().split(/\s+/).map(Number),pows=Array.from({length:11},(_,i)=>3**i),dig=(x,i)=>Math.floor(x/pows[i])%3,decode=(x,n)=>pows.slice(0,n).map((_,j)=>dig(x,j)),encode=r=>r.reduce((s,t,j)=>s+pows[j]*(t%3),0);
 const mod=x=>(x%3+3)%3,inv=M=>{const n=M.length;if(M.some(r=>r.length!==n))throw Error('not square');const E=M.map((r,i)=>[...r,...M.map((_,j)=>Number(i===j))]);let dd=1;
  for(let j=0;j<n;j++){let a=j;while(a<n&&!E[a][j])a++;if(a===n)return [null,0];if(a!==j){[E[a],E[j]]=[E[j],E[a]];dd=3-dd;}const t=E[j][j];dd=dd*t%3;E[j]=E[j].map(x=>x*t%3);for(let i=0;i<n;i++)if(i!==j&&E[i][j]){const k=E[i][j];E[i]=E[i].map((x,h)=>mod(x-k*E[j][h]));}}return [E.map(r=>r.slice(n)),dd]};
 const times=(M,v)=>M.map(r=>mod(r.reduce((a,x,j)=>a+x*v[j],0)));
 const data=[];for(let at=0;at<input.length;){const [layout,mask,n,rank,disc]=input.slice(at,at+5);at+=5;let B=[];for(let a=0;a<6;a++){B.push(input.slice(at,at+4));at+=4;}let V=input.slice(at,at+n);at+=n;if(layout!==selected)continue;
  const opp=[[0,5],[1,4],[2,3]].map(([i,j])=>[B[i],B[j]]).filter(pair=>new Set(pair.flat()).size===8);
 if(opp.length!==3)throw Error('opposite pattern');
 const light=b=>b.slice(2).filter(i=>i<12).length;
 const fixed=opp.sort((a,b)=>b.reduce((s,t)=>s+light(t),0)-a.reduce((s,t)=>s+light(t),0))[0];
 const rest=B.filter(b=>!fixed.includes(b)).sort((a,b)=>Number(light(b)>0)-Number(light(a)>0)),params=rest.map(b=>b.slice(2).find(i=>i<12)??b[2]);
 let basis=[...fixed[0].slice(0,3),...fixed[1].slice(0,3),...params];let X=Array.from({length:10},(_,i)=>basis.map(j=>dig(V[j],i))),[T]=inv(X);if(!T)throw Error('basis');const Y=V.map(v=>encode(times(T,decode(v,10))));
 let known=fixed.flat().filter(x=>x<12),G=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>mod(known.reduce((s,k)=>s+dig(Y[k],i)*dig(Y[k],j),0))));const variables=[];
 for(let j=0;j<rest.length;j++){const h=rest[j],u=params[j],q=h.slice(2).find(k=>k!==u),sg=dig(Y[q],6+j),delta=Y[q]%729;
 if(Y[u]!==pows[6+j]||!sg||[0,1,2,3].some(k=>k!==j&&dig(Y[q],6+k)))throw Error('nonlinear mixed field');
 const m=light(h),d=m===2?2:m;let shift=0;if(m===2){shift=encode(decode(delta,6).map(a=>mod(-sg*a)));for(let a=0;a<6;a++)for(let b=0;b<6;b++)G[a][b]=mod(G[a][b]-dig(delta,a)*dig(delta,b));}
 variables.push({p:u,q,sg,delta,m,d,shift});}
 function ip(a,b){return mod(a.reduce((s,t,i)=>s+t*G[i].reduce((z,v,j)=>z+v*b[j],0),0));}
 const plus=(a,b,c=1)=>a.map((x,j)=>mod(x+c*b[j]));
 let basisG=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>+(i===j))),axes=[],vals=[];
 while(basisG.length){let k=basisG.findIndex(b=>ip(b,b));if(k<0){let v=-1,w=-1;for(let i=0;i<basisG.length;i++)for(let j=i+1;j<basisG.length;j++)if(ip(basisG[i],basisG[j])){v=i;w=j;}if(v<0)break;basisG[v]=plus(basisG[v],basisG[w]);k=v;}
 const e=basisG.splice(k,1)[0],z=ip(e,e);axes.push(e);vals.push(z);basisG=basisG.map(b=>plus(b,e,-ip(e,b)*z));}
 const radical=basisG; const rad=radical.length,gr=axes.length,ng=variables.filter(x=>x.d).length;
 if(rank!==gr+ng||!inv([...axes,...radical])[0])throw Error('covariance decomposition');
 const F=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>mod(axes.reduce((s,a,k)=>s+a[i]*vals[k]*a[j],0))));
 data.push({layout,mask,basis,Y,B:[...fixed,...rest],F,radical,variables,gr,target:3+ng-gr});}
 return data;
}
import {readFileSync,writeFileSync} from 'node:fs';const [srcPath,boundary,out]=process.argv.slice(2);if(!out)throw Error('usage: node normalize-light-slices.mjs standard-ten.txt rank-seven-light-boundaries.json light-slice-orbits.json');const ds=prepare(readFileSync(srcPath,'utf8'),6),rows=JSON.parse(readFileSync(boundary,'utf8')),items=[],norm=q=>{const a=Array.from({length:6},(_,i)=>Math.floor(q/(3**i))%3);return Math.min(q,a.reduce((s,t,i)=>s+3**i*((3-t)%3),0));};for(const rec of rows.filter(x=>x.layout===6)){const d=ds.find(s=>s.mask===rec.mask),delta=d.variables.slice(2).map(v=>norm(v.delta));for(const r of rec.primary.rows){const V=[...r.marks,...delta],B=d.B.slice(0,4),E=d.B.slice(4).flatMap((q,i)=>q.slice(0,2).map(h=>[h,15+i])),w=V.map((_,i)=>i<4?4:i<12?1:i<15?2:5);items.push({V,B,E,w,origin:[rec.mask,...r.a]});}}const res=shortFrameClasses(items);writeFileSync(out,JSON.stringify(res)+'\n');
