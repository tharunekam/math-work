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
    return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }throw Error('failed rank-three recovery');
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
function verifyMaps(items,orbits){const pm=[1,3,9,27,81,243],vec=x=>pm.map(p=>(Math.floor(x/p)%3)),pack=v=>v.reduce((s,t,i)=>s+pm[i]*(((t%3)+3)%3),0),canon=v=>Math.min(pack(v),pack(v.map(x=>-x))),shape=a=>a.map(z=>[...z].sort((x,y)=>x-y).join('/')).sort().join(';');const sizes=new Uint32Array(orbits.classes.length);for(let i=0;i<items.length;i++){const r=items[i],wi=orbits.witnesses[i],s=orbits.classes[wi.idx];if(JSON.stringify(wi.origin)!==JSON.stringify(r.origin))throw Error('origin');const T=wi.linear.map(vec),trans=x=>{const v=vec(x);return canon(pm.map((_,a)=>v.reduce((u,k,j)=>u+k*T[j][a],0)));};if(new Set(Array.from({length:729},(_,j)=>trans(j))).size!==365)throw Error('singular coordinate change');const p=r.V.map(x=>s.V.indexOf(trans(x)));if(p.some(x=>x<0)||new Set(p).size!==19)throw Error('point mismatches');const sat=r.w.map((v,i)=>v===4||v===3&&r.B.every(b=>!b.includes(i))?p[i]:-1).filter(t=>t>=0).sort((a,b)=>a-b);const w=[4,4,4,4,1,1,1,1,1,1,1,1,2,2,2,3,3,3,3];if(r.w.some((v,i)=>v!==w[p[i]])||shape(r.B.map(u=>u.map(i=>p[i])))!==shape(s.B)||shape(r.E.map(u=>u.map(i=>p[i])))!==shape(s.E)||JSON.stringify(sat)!==JSON.stringify(s.sat))throw Error('not the same matching problem');sizes[wi.idx]++;}if(sizes.some((k,i)=>k!==orbits.classes[i].multiplicity))throw Error('multiplicity mismatch');return {source_graphs:items.length,representatives:sizes.length,invertible_maps:items.length,original_positive_ray_images:19*items.length,double_plane_images:6*items.length,partner_pair_images:items.reduce((s,r)=>s+r.E.length,0),saturated_ray_images:orbits.witnesses.reduce((a,r)=>a+orbits.classes[r.idx].sat.length,0),sizes:[...sizes]};}
import {readFileSync} from 'node:fs';const [sPath,rPath]=process.argv.slice(2);if(!rPath)throw Error("usage: node verify-final-matching-maps.mjs standard-ten.txt mixed-rank-six-sections.json");const src=readFileSync(sPath,'utf8'),data=JSON.parse(readFileSync(rPath,'utf8')),geo=sixGeometry(),items=[];for(const r of data.results.filter(r=>r.section.exceptions.length).sort((a,b)=>(a.layout===11?0:1)-(b.layout===11?0:1))){const d=prepare(src,r.layout).find(x=>x.mask===r.mask);for(const [a,inside,exs] of r.section.exceptions){if(inside.length)throw Error('unexpected pivot');const s=geo.material(d,a);for(const [e,graphs] of exs){const V=[...s.C,...e],w=V.map((x,i)=>i<4?4:i<12?1:s.negative.includes(x)?2:3);for(const [j,E] of graphs.entries())items.push({V,w,B:s.B,E,origin:[r.layout,r.mask,...a,e,j]});}}}console.log(JSON.stringify(verifyMaps(items,data.matching)));
