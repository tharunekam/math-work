import fs from "node:fs";

function prepare(source,selected){
 const input=source.trim().split(/\s+/).map(Number),pows=Array.from({length:11},(_,i)=>3**i),dig=(x,i)=>Math.floor(x/pows[i])%3,decode=(x,n)=>pows.slice(0,n).map((_,j)=>dig(x,j)),encode=r=>r.reduce((s,t,j)=>s+pows[j]*(t%3),0);
 const mod=x=>(x%3+3)%3,inv=M=>{const n=M.length;if(M.some(r=>r.length!==n))throw Error('not square');const E=M.map((r,i)=>[...r,...M.map((_,j)=>Number(i===j))]);let dd=1;
  for(let j=0;j<n;j++){let a=j;while(a<n&&!E[a][j])a++;if(a===n)return [null,0];if(a!==j){[E[a],E[j]]=[E[j],E[a]];dd=3-dd;}const t=E[j][j];dd=dd*t%3;E[j]=E[j].map(x=>x*t%3);for(let i=0;i<n;i++)if(i!==j&&E[i][j]){const k=E[i][j];E[i]=E[i].map((x,h)=>mod(x-k*E[j][h]));}}return [E.map(r=>r.slice(n)),dd]};
 const times=(M,v)=>M.map(r=>mod(r.reduce((a,x,j)=>a+x*v[j],0)));
 const data=[];for(let at=0;at<input.length;){const [layout,mask,n,rank,disc]=input.slice(at,at+5);at+=5;let B=[];for(let a=0;a<6;a++){B.push(input.slice(at,at+4));at+=4;}let V=input.slice(at,at+n);at+=n;if(layout!==selected)continue;
  const fixed=B.filter(b=>b.slice(2).every(i=>i<12)),rest=B.filter(b=>!fixed.includes(b)),params=rest.map(b=>b.slice(2).find(i=>i<12));if(fixed.length!==2||new Set(fixed.flat()).size!==8||params.length!==4||params.some(i=>i==null))throw Error('unrecognized double planes');
  let basis=[...fixed[0].slice(0,3),...fixed[1].slice(0,3),...params];const X=Array.from({length:10},(_,i)=>basis.map(j=>dig(V[j],i))),[T]=inv(X);if(!T)throw Error('basis');const Y=V.map(v=>encode(times(T,decode(v,10))));
  let G=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>mod(fixed.flat().reduce((s,k)=>s+dig(Y[k],i)*dig(Y[k],j),0))));let [F,dd]=inv(G);if(!F||dd!==1)throw Error('fixed Gram');
  for(let j=0;j<4;j++){let u=params[j],t=rest[j].slice(2).find(i=>i!==u);if(Y[u]!==pows[6+j]||!dig(Y[t],6+j)||[0,1,2,3].some(k=>k!==j&&dig(Y[t],6+k)))throw Error('bad parameter')}
  data.push({layout,mask,basis,Y,B:[...fixed,...rest],F});}
 return data;
}

function scan({mask,Y,B,F},first=0,last=1000){
 const n=729, pw=[1,3,9,27,81,243,729,2187,6561,19683],A=new Uint16Array(n*n),P=new Uint16Array(n*n),M=new Uint16Array(n*n),neg=new Uint16Array(n),ray=new Uint16Array(n);
 const V=Array.from({length:n},(_,x)=>pw.slice(0,6).map(p=>Math.floor(x/p)%3));
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)A[a*n+b]=(a%3+b%3)%3+3*A[Math.floor(a/3)*n+Math.floor(b/3)];
 for(let x=0;x<n;x++){neg[x]=A[x*n+x];ray[x]=Math.min(x,neg[x])}
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){P[a*n+b]=ray[A[a*n+b]];M[a*n+b]=ray[A[a*n+neg[b]]]}
 let count=0;const seen=new Uint32Array(n),owners=new Uint32Array(n),tags=new Uint8Array(n);const used=Array.from({length:4},()=>new Int32Array(19));
 function good(C){
  ++count;for(let j=0;j<C.length;j++){let v=C[j];if(v){if(seen[v]===count)return false;seen[v]=count;}}
  for(let i=0;i<C.length;i++)if(C[i])for(let j=0;j<i;j++)if(C[j]){let e=C[i]*n+C[j];if(seen[P[e]]===count||seen[M[e]]===count)return false;}
  for(let i=0;i<6;i++){let b=B[i];if(!C[b[2]]||!C[b[3]])continue;let tag=i+1,k=0;
   for(let j=0;j<4;j++)for(let h=0;h<j;h++){let e=C[b[j]]*n+C[b[h]];
    for(let u of [P[e],M[e]]){if(seen[u]===count)return false;if(owners[u]===count){if(tags[u]!==tag)return false;}else{k++;owners[u]=count;tags[u]=tag;}}
   }if(k!==9)return false;
   for(let h=0;h<2;h++)for(const j of b)used[b[h]][j]=count;
  }
  for(let h=0;h<4;h++)for(let j=0;j<C.length;j++)if(C[j]&&h!==j&&used[h][j]!==count){if(j<4&&j<h)continue;let e=C[h]*n+C[j],tag=j<4?20+h*4+j:h+8;for(let u of [P[e],M[e]]){if(seen[u]===count||(owners[u]===count&&tags[u]!==tag))return false;owners[u]=count;tags[u]=tag;}}
  return true
 }
 const f=new Uint8Array(n*n);for(let x=0;x<n;x++){let u=F.map(r=>r.reduce((a,t,j)=>a+t*V[x][j],0)%3);
 for(let y=0;y<n;y++){let b=0;for(let i=0;i<6;i++)b+=u[i]*V[y][i];f[x*n+y]=b%3;}}
 const C=Y.map(v=>v<n?ray[v]:0),opts=[],labels=[];if(!good(C))throw Error('base');
 for(let i=0;i<4;i++){const b=B[2+i],p=Math.min(b[2],b[3]),q=Math.max(b[2],b[3]);labels.push([p,q]);let v=Y[q]%n,sg=Math.floor(Y[q]/pw[6+i])%3,list=[];
  for(let x=1;x<n;x++){const g=f[x*n+x];if(!g)continue;C[p]=ray[x];C[q]=ray[A[v*n+(sg===1?x:neg[x])]];if(C[q]&&good(C))list.push([x,C[p],C[q],g]);}
  C[p]=C[q]=0;opts.push(list);
 }
 const conn=Array.from({length:4},()=>Array(4));const paircounts=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const table=new Uint8Array(opts[i].length*opts[j].length);conn[i][j]=table;let total=0;for(let a=0;a<opts[i].length;a++){let U=opts[i][a];C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];for(let b=0;b<opts[j].length;b++){let v=opts[j][b];if(!!f[U[0]*n+v[0]]!==(U[3]===1&&v[3]===1))continue;
  C[labels[j][0]]=v[1];C[labels[j][1]]=v[2];if(good(C)){table[a*opts[j].length+b]=1;total++}
 }C[labels[j][0]]=C[labels[j][1]]=0;} C[labels[i][0]]=C[labels[i][1]]=0;paircounts.push(total);}
 const anchors=[0,0,0,0],coeff=[0,0,0,0],ids=[0,0,0,0],stats=[0,0,0,0],raw=[];
 const fact=new Map(), index=(H)=>H[0]*243+H[1]*81+H[2]*27+H[3]*9+H[4]*3+H[5];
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
  const originalFamilies=[],samples=[];let ord=0;function classify(){
   if(!coeff.some(x=>x))return;ord++;const T=C.slice(),ng=recover();
   for(let u of ng){const j=T.indexOf(u);if(j<0)T.push(u);else if(j<12)return;}
   if(good(T)){originalFamilies.push(...anchors);if(samples.length<3)samples.push({a:anchors.slice(),negative:ng,marks:T});}
  }function combine(i){for(let j=(i===0?first:0);j<(i===0?Math.min(last,opts[i].length):opts[i].length);j++){const U=opts[i][j];let b=U[3]===1?1:0,sign=false,okay=true;for(let h=0;h<i;h++){if(!conn[h][i][ids[h]*opts[i].length+j]){okay=false;break;}if(b&&coeff[h]&&!sign){b=2*f[U[0]*n+anchors[h]]*coeff[h]%3;sign=true;}}
 if(!okay)continue;for(let h=0;h<i;h++)if((f[U[0]*n+anchors[h]]+b*coeff[h])%3)okay=false;if(!okay)continue;
 coeff[i]=b;ids[i]=j;anchors[i]=U[0];C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];
 if(good(C)){stats[i]++;if(i<3)combine(i+1);else classify();}
 C[labels[i][0]]=C[labels[i][1]]=0;}}
 combine(0);return {mask,first,last:Math.min(last,opts[0].length),single_opts:opts.map(x=>x.length),pairs:paircounts,prefix:stats,geometric:ord,augmented:originalFamilies.length/4,samples,raw:originalFamilies};}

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

function partnerGeometry({C,B},V,w,g){
 const {P,M,orth,R}=g,n=729,degree=V.map((_,i)=>B.filter(b=>b.includes(i)).length),cap=w.map((v,i)=>3*v-4+degree[i]),mn=w.map((v,i)=>Math.max(0,9*v-22-degree[i])),covered=Array.from({length:19},()=>new Uint8Array(19)),obs=new Uint8Array(n);
 for(const b of B)for(let a of b)for(let z of b)if(a!==z)covered[a][z]=1;
 const single=[];for(let h=0;h<4;h++)for(let i=4;i<19;i++)if(!covered[h][i])single.push([h,i]);
 const sec=(a,b)=>[P[V[a]*n+V[b]],M[V[a]*n+V[b]]];
 for(let i=0;i<19;i++)for(let j=0;j<i;j++)if(covered[i][j]||j<4&&i>=4)for(let x of sec(i,j))obs[x]=1;
 const heavy=Array.from({length:15},(_,i)=>i+4).filter(i=>mn[i]).sort((i,j)=>(cap[i]-mn[i])-(cap[j]-mn[j]));
 const E=[],by=Array.from({length:19},()=>[]),hS=new Set(heavy);
 for(let a=4;a<19;a++)for(let b=a+1;b<19;b++)if(cap[a]&&cap[b]&&!covered[a][b]&&(hS.has(a)||hS.has(b))){
  let [p,q]=sec(a,b);if(!obs[p]&&!obs[q]){by[a].push(E.length);by[b].push(E.length);E.push([a,b,p,q]);}}
 if(heavy.some(h=>by[h].length<mn[h]))return [0,[]];
 const lhs=R.map((_,j)=>w.reduce((t,p,k)=>t+p*orth[V[k]][j],0)-2-3*B.filter(b=>b.every(i=>orth[V[i]][j])).length-single.filter(([a,b])=>orth[V[a]][j]&&orth[V[b]][j]).length);
 const got=new Uint8Array(19),occ=new Uint8Array(n),closed=new Uint8Array(19),chosen=[],kept=[];let raw=0;
 function visit(j){if(j===heavy.length){raw++;for(let k=0;k<R.length;k++)if(lhs[k]<chosen.filter(t=>orth[V[E[t][0]]][k]&&orth[V[E[t][1]]][k]).length)return;kept.push(chosen.map(t=>E[t].slice(0,2)));return;}
  let h=heavy[j],pool=by[h].filter(t=>!closed[E[t][0]]&&!closed[E[t][1]]&&!occ[E[t][2]]&&!occ[E[t][3]]);
  function subsets(i){if(got[h]>cap[h]||got[h]+pool.length-i<mn[h])return;
   if(i===pool.length){closed[h]=1;visit(j+1);closed[h]=0;return;}
   subsets(i+1);let t=pool[i],[a,b,p,q]=E[t];if(got[a]>=cap[a]||got[b]>=cap[b]||occ[p]||occ[q])return;
   got[a]++;got[b]++;occ[p]=occ[q]=1;chosen.push(t);subsets(i+1);chosen.pop();occ[p]=occ[q]=0;got[a]--;got[b]--;
  }subsets(0);
 }visit(0);return [raw,kept];
}

const data=prepare(fs.readFileSync(new URL('./standard-ten.txt',import.meta.url),'utf8'),12);
const published=JSON.parse(fs.readFileSync(new URL('./rank-ten-direct-census.json',import.meta.url),'utf8'));
const g=sixGeometry(); 
for (const d of data) {
  const output=scan(d,0,1000);
  const expected=published.masks[d.mask];
  const {samples,raw,...statistics}=output;
  if (JSON.stringify(statistics)!==JSON.stringify(expected.statistics)) throw Error('Signed core census differs for mask '+d.mask);
  const rows=[];
  const totals=[0,0,0,0,0,0];
  for (let j=0;j<raw.length;j+=4) {
    const a=raw.slice(j,j+4);
    const v=g.material(d,a);
    const s=g.sections(v);
    let surviving=0;
    for (const ext of s.kept) {
      const [n,graphs]=partnerGeometry(v,[...v.C,...ext],[...s.weights,...ext.map(()=>3)],g);
      totals[4]+=n; totals[5]+=graphs.length;
      if (graphs.length) surviving++;
    }
    totals[0]++; totals[1]+=s.inside.length; totals[2]+=s.cap; totals[3]+=s.kept.length;
    rows.push([...a,s.inside.length,s.cap,s.kept.length,surviving]);
  }
  if (JSON.stringify(rows)!==JSON.stringify(expected.cores)||JSON.stringify(totals)!==JSON.stringify(expected.section_totals)) throw Error('Physical section census differs for mask '+d.mask);
  console.log(d.mask,totals);
}
