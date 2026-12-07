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
const alternatePrepare=function prepare(source,selected){
 const input=source.trim().split(/\s+/).map(Number),pows=Array.from({length:11},(_,i)=>3**i),dig=(x,i)=>Math.floor(x/pows[i])%3,decode=(x,n)=>pows.slice(0,n).map((_,j)=>dig(x,j)),encode=r=>r.reduce((s,t,j)=>s+pows[j]*(t%3),0);
 const mod=x=>(x%3+3)%3,inv=M=>{const n=M.length;if(M.some(r=>r.length!==n))throw Error('not square');const E=M.map((r,i)=>[...r,...M.map((_,j)=>Number(i===j))]);let dd=1;
  for(let j=0;j<n;j++){let a=j;while(a<n&&!E[a][j])a++;if(a===n)return [null,0];if(a!==j){[E[a],E[j]]=[E[j],E[a]];dd=3-dd;}const t=E[j][j];dd=dd*t%3;E[j]=E[j].map(x=>x*t%3);for(let i=0;i<n;i++)if(i!==j&&E[i][j]){const k=E[i][j];E[i]=E[i].map((x,h)=>mod(x-k*E[j][h]));}}return [E.map(r=>r.slice(n)),dd]};
 const times=(M,v)=>M.map(r=>mod(r.reduce((a,x,j)=>a+x*v[j],0)));
 const data=[];for(let at=0;at<input.length;){const [layout,mask,n,rank,disc]=input.slice(at,at+5);at+=5;let B=[];for(let a=0;a<6;a++){B.push(input.slice(at,at+4));at+=4;}let V=input.slice(at,at+n);at+=n;if(layout!==selected)continue;
  const opp=[[0,5],[1,4],[2,3]].map(([i,j])=>[B[i],B[j]]).filter(pair=>new Set(pair.flat()).size===8);
 if(opp.length!==3)throw Error('opposite pattern');
 const light=b=>b.slice(2).filter(i=>i<12).length;
 let fixed=opp.sort((a,b)=>b.reduce((s,t)=>s+light(t),0)-a.reduce((s,t)=>s+light(t),0))[0];
 const rest=B.filter(b=>!fixed.includes(b)).reverse().sort((a,b)=>Number(light(b)>0)-Number(light(a)>0)),params=rest.map(b=>b.slice(2).reverse().find(i=>i<12)??b[3]);
 fixed=fixed.slice().reverse().map(([a,b,u,v])=>[b,a,v,u]);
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
};
function originalTuples(old,nw,raw){const n=729,p=[1,3,9,27,81,243],pow=[...p,729,2187,6561,19683],A=new Uint16Array(n*n),neg=new Uint16Array(n),dig=(x,j)=>Math.floor(x/pow[j])%3;for(let i=0;i<n;i++){for(let j=0;j<n;j++)A[i*n+j]=(i%3+j%3)%3+3*A[(i/3|0)*n+(j/3|0)];neg[i]=A[i*n+i];}
 const oldLow=old.basis.slice(0,6).map(i=>nw.Y[i]);if(oldLow.some(x=>x>=n))throw Error('complement changed');let vals=[0],T=new Uint16Array(n);for(let i=0;i<6;i++){const im=oldLow[i];for(const x of vals.slice())for(const [j,t] of [[im,p[i]],[neg[im],2*p[i]]]){const c=A[x*n+j];T[c]=T[x]+t;vals.push(c);}}if(new Set(vals).size!==729)throw Error('coordinate transformation singular');
 const forms=old.basis.slice(6).map(z=>nw.Y[z]),tuples=[];for(let off=0;off<raw.length;off+=4){const v=forms.map(y=>{let t=y%729;for(let j=0;j<4;j++){const s=dig(y,6+j),u=raw[off+j];if(s)t=A[t*n+(s===1?u:neg[u])];}return T[t];});tuples.push(v.join(','));}return tuples.sort();}
function sixGeometry(){
 const n=729, pw=[1,3,9,27,81,243,729,2187,6561,19683],A=new Uint16Array(n*n),P=new Uint16Array(n*n),M=new Uint16Array(n*n),neg=new Uint16Array(n),ray=new Uint16Array(n);
 const V=Array.from({length:n},(_,x)=>pw.slice(0,6).map(p=>Math.floor(x/p)%3));
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)A[a*n+b]=(a%3+b%3)%3+3*A[Math.floor(a/3)*n+Math.floor(b/3)];
 for(let x=0;x<n;x++){neg[x]=A[x*n+x];ray[x]=Math.min(x,neg[x])}
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){P[a*n+b]=ray[A[a*n+b]];M[a*n+b]=ray[A[a*n+neg[b]]]}
 
 const C=new Array(16);const fact=new Map(), index=(H)=>H[0]*243+H[1]*81+H[2]*27+H[3]*9+H[4]*3+H[5];
  for(let t=0;t<19683;t++){const L=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>Math.floor(t/pw[i*3+j])%3));
   const det=(L[0][0]*(L[1][1]*L[2][2]-L[1][2]*L[2][1])+L[0][1]*(L[1][2]*L[2][0]-L[1][0]*L[2][2])+L[0][2]*(L[1][0]*L[2][1]-L[1][1]*L[2][0]))%3;
   if(!det)continue;const vv=(i,j)=>L[i].reduce((a,x,k)=>a+x*L[j][k],0)%3;const k=index([vv(0,0),vv(0,1),vv(1,1),vv(0,2),vv(1,2),vv(2,2)]);if(fact.has(k))continue;
   const table=new Uint8Array(27);for(let x=0;x<27;x++){const v=V[x];let j=L.map(r=>r.reduce((a,m,k)=>a+m*v[k],0)%3);table[j[0]+3*j[1]+9*j[2]]=x;} fact.set(k,table);
  }
  function recover(){
   let G=Array.from({length:6},()=>new Uint8Array(6));for(let j=0;j<12;j++){let v=V[C[j]];for(let a=0;a<6;a++)for(let b=0;b<=a;b++)G[a][b]+=v[a]*v[b];}
   for(let a=0;a<6;a++)for(let b=0;b<=a;b++)G[a][b]=G[b][a]=G[a][b]%3;
   for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){const tab=fact.get(index([G[i][i],G[i][j],G[j][j],G[i][k],G[j][k],G[k][k]]));if(!tab)continue;
    const out=[0,0,0];for(let a=0;a<6;a++){let v=V[tab[G[a][i]+3*G[a][j]+9*G[a][k]]];for(let b=0;b<3;b++)out[b]+=pw[a]*v[b];}
    for(let u=0;u<6;u++)for(let v=0;v<=u;v++)if(out.reduce((s,x)=>s+V[x][u]*V[x][v],0)%3!==G[u][v])return [];return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }return [];
  }
  
 const R=Array.from({length:n},(_,i)=>i).filter(v=>v&&ray[v]===v),orth=Array.from({length:n},(_,x)=>Uint8Array.from(R,z=>+(V[x].reduce((s,a,j)=>s+a*V[z][j],0)%3===0)));
 function material({Y,B},a){for(let i=0;i<16;i++){let v=Y[i]%n;for(let j=0;j<4;j++){const t=Math.floor(Y[i]/pw[6+j])%3;if(t)v=A[v*n+(t===1?a[j]:neg[a[j]])];}C[i]=ray[v];}const negs=recover();return {C:[...C,...negs.filter(x=>!C.includes(x))],negative:negs,B};}
 function sections({C,negative,B}){
 let w=C.map((v,i)=>i<4?4:i<12?1:negative.includes(v)?2:3),need=19-C.length,covered=Array.from({length:19},()=>new Uint8Array(19)),oub=new Uint8Array(n),pair=(x,y)=>[P[x*n+y],M[x*n+y]],single=[],bad=new Uint8Array(n),tag=new Uint8Array(n);
 for(const b of B)for(let j=0;j<4;j++)for(let i=0;i<j;i++){let u=b[j],v=b[i];covered[u][v]=covered[v][u]=1;for(let t of pair(C[u],C[v]))oub[t]=1;}
 for(let h=0;h<4;h++)for(let i=4;i<C.length;i++)if(!covered[h][i]){single.push([h,i]);for(let t of pair(C[h],C[i]))oub[t]=1;}
 bad.set(oub);for(let j=0;j<C.length;j++){bad[C[j]]=1;for(let i=0;i<j;i++)for(let t of pair(C[i],C[j]))bad[t]=1;}
 const pi=new Uint8Array(bad);for(let o of R)if(oub[o])for(let a of C)for(let t of pair(o,a))pi[t]=1;
 const inside=R.filter(v=>!pi[v]),aux=[],mt=Array(n);
 for(let x of R)if(!bad[x]){let hh=C.slice(0,4).flatMap(h=>pair(x,h));if(!hh.some(t=>oub[t])&&new Set(hh).size===8){aux.push(x);mt[x]=hh;}}
 const compat=(a,b)=>!pair(a,b).some(t=>C.includes(t))&&mt[a].every((t,i)=>mt[b].every((s,j)=>s!==t||i>>1===j>>1));
 const base=R.map((_,j)=>3-C.slice(0,4).reduce((s,t)=>s+orth[t][j],0)),left=R.map((_,j)=>w.reduce((s,v,k)=>s+v*orth[C[k]][j],0)-2-3*B.filter(b=>b.every(i=>orth[C[i]][j])).length-single.filter(([h,l])=>orth[C[h]][j]&&orth[C[l]][j]).length);
 let cap=0,kept=[];
 function add(seq,options){if(seq.length===need){cap++;for(let j=0;j<R.length;j++)if(left[j]+base[j]*seq.reduce((s,t)=>s+orth[t][j],0)<0)return;kept.push(seq);return;}
  for(let j=0;j<options.length;j++){let x=options[j];add([...seq,x],options.slice(j+1).filter(y=>compat(x,y)&&seq.every(z=>!pair(z,x).includes(y))));}}
 add([],aux);return {inside,cap,kept,weights:w,extras:aux.length};
 }
 return {material,sections,pw,P,M,A,R,ray,orth};
}
function scanCollapsed(d,g,useBorder=true){
 const n=729,{P,M,A,ray,R}=g,pw=[1,3,9,27,81,243],v=Array.from({length:n},(_,k)=>pw.map(p=>Math.floor(k/p)%3)),dot=(x,y)=>x.reduce((s,t,j)=>s+t*y[j],0)%3,phi=(x,y)=>d.F.reduce((s,row,i)=>s+v[x][i]*dot(row,v[y]),0)%3,neg=x=>A[x*n+x];
 const B=d.B.slice(0,4),fixed=d.B.slice(0,2),opts=[],C=d.Y.slice(0,12).map(x=>x<729?ray[x]:0),changed=d.variables.slice(0,2),directCount=[0,0],rows=[];
 function compatible(C,polars){const S=new Set(C.filter(x=>x)),obs=new Map(),known=new Set(),mask=new Set();if(S.size!==C.filter(x=>x).length)return null;const all=[...S];for(let i=0;i<all.length;i++)for(let j=0;j<i;j++){const a=all[i]*n+all[j];if(S.has(P[a])||S.has(M[a]))return null;}for(const [j,b] of B.entries())if(b.every(i=>C[i])){const loc=new Set();for(const [u,a] of b.entries())for(const k of b.slice(0,u)){const idx=C[a]*n+C[k];for(const t of [P[idx],M[idx]])loc.add(t);known.add(Math.min(a,k)*20+Math.max(a,k));}if(loc.size!==9)return null;for(const t of loc){if(obs.has(t)||S.has(t))return null;obs.set(t,j);}}
 for(let h=0;h<4;h++)for(let i=h+1;i<C.length;i++)if(C[i]&&!known.has(h*20+i)){let a=C[h]*n+C[i];for(const t of [P[a],M[a]]){if(obs.has(t)||S.has(t))return null;obs.set(t,4+h);}}
 if(!polars)return [];let not=new Set([...S,...obs.keys()]);for(let i=0;i<all.length;i++)for(let j=0;j<i;j++){const idx=all[i]*n+all[j];not.add(P[idx]);not.add(M[idx]);}for(const t of obs.keys())for(const k of all){const idx=t*n+k;not.add(P[idx]);not.add(M[idx]);}return R.filter(x=>!not.has(x));}
 if(d.gr!==5||d.target||d.radical.length!==1||d.variables.map(x=>x.d).join()!=='2,2,0,0')throw Error('outside zero border');
 for(let j=0;j<2;j++){const t=changed[j],raw=[];for(let x=1;x<n;x++){const mid=A[x*n+t.shift];if(useBorder&&(dot(d.radical[0],v[mid])||phi(mid,mid)!==1))continue;const a=ray[x],b=ray[A[t.delta*n+(t.sg===1?x:neg(x))]];if(!b)continue;C[t.p]=a;C[t.q]=b;if(compatible(C,false))raw.push([x,mid,a,b]);}C[t.p]=C[t.q]=0;opts.push(raw);}
 for(const a of opts[0])for(const b of opts[1]){if(useBorder&&phi(a[1],b[1]))continue;directCount[0]++;for(const [j,t] of changed.entries()){const u=[a,b][j];C[t.p]=u[2];C[t.q]=u[3];}if(!compatible(C,false))continue;directCount[1]++;const mat=g.material(d,[a[0],b[0],0,0]),ng=mat.negative;if(ng.length!==3||ng.some(x=>C.includes(x)))continue;const marks=C.concat(ng),inside=compatible(marks,true);if(!inside)continue;rows.push({a:[a[0],b[0]],marks,negative:ng,inside});}return {layout:d.layout,mask:d.mask,options:opts.map(a=>a.length),pair_counts:directCount,rows};}
function run(input){const g=sixGeometry(),all=[];for(const id of [0,6]){const aa=alternatePrepare(input,id);for(const d of prepare(input,id).filter(x=>id!==6||[0,1,6,7].includes(x.mask))){const x=scanCollapsed(d,g),a=aa.find(z=>z.mask===d.mask),q=scanCollapsed(a,g,false);const A=x.rows.map(r=>r.a.join()).sort(),B=originalTuples(d,a,q.rows.flatMap(r=>[...r.a,0,0])).map(s=>s.split(',').slice(0,2).join()).sort();if(A.length!==B.length||A.some((z,i)=>z!==B[i])||[...x.rows,...q.rows].some(r=>r.inside.length))throw Error('normalized physical disagreement');all.push({layout:id,mask:d.mask,primary:x,secondary:{options:q.options,pair_counts:q.pair_counts,normalized_equal:B.length}});}}return all;}
import {readFileSync,writeFileSync} from 'node:fs';const [inp,out]=process.argv.slice(2);if(!out)throw Error('usage: node rank-seven-light-slice.mjs standard-ten.txt rank-seven-light-boundaries.json');writeFileSync(out,JSON.stringify(run(readFileSync(inp,'utf8')))+'\n');
