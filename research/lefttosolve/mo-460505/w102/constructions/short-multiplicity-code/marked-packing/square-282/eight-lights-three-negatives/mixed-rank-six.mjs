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
const borderZero=function scan({mask,Y,B,F,radical,variables,gr,target},first=0,last=1000,mode=1){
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
 const lambda=(r,v)=>r.reduce((s,k,j)=>s+k*V[v][j],0)%3;
 if(gr!==5||target!==0||radical.length!==1||variables.some((v,i)=>v.d!==(i<2?2:0)))throw Error('zero bordered form');
 for(let i=0;i<4;i++){const {p,q,sg,delta,d,shift}=variables[i];labels.push([p,q]);let list=[];
  for(let x=1;x<n;x++){let v=A[x*n+shift],w=lambda(radical[0],v),di=(d+f[v*n+v])%3;if(d&&(w||di))continue;
   C[p]=ray[x];C[q]=ray[A[delta*n+(sg===1?x:neg[x])]];
   if(C[q]&&good(C))list.push([x,C[p],C[q],v,w,di,w?2*w*di%3:0]);}
  C[p]=C[q]=0;opts.push(list);
 }
 const conn=Array.from({length:4},()=>Array(4)),paircounts=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const table=new Uint8Array(opts[i].length*opts[j].length);conn[i][j]=table;let total=0;
  for(let ai=0;ai<opts[i].length;ai++){const u=opts[i][ai];C[labels[i][0]]=u[1];C[labels[i][1]]=u[2];for(let bi=0;bi<opts[j].length;bi++){const v=opts[j][bi], dot=f[u[3]*n+v[3]];
   if(i<2&&j<2&&dot)continue;
   C[labels[j][0]]=v[1];C[labels[j][1]]=v[2];
   if(good(C)){table[ai*opts[j].length+bi]=1;total++;}}
   C[labels[j][0]]=C[labels[j][1]]=0;}C[labels[i][0]]=C[labels[i][1]]=0;paircounts.push(total);
 }
 const anchors=[0,0,0,0],ids=[0,0,0,0],stats=[0,0,0,0];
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
    for(let ra=0;ra<6;ra++)for(let rb=0;rb<=ra;rb++)if((V[out[0]][ra]*V[out[0]][rb]+V[out[1]][ra]*V[out[1]][rb]+V[out[2]][ra]*V[out[2]][rb])%3!==G[ra][rb])return [];return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }return [];
  }
  let ng=[];const originalFamilies=[],samples=[];let ord=0;function classify(){
   const T=C.slice();if(!ng.length)throw Error("lost negative triple");ord++;
   for(let u of ng){const j=T.indexOf(u);if(j<0)T.push(u);else if(j<12)return;}
   if(good(T)){originalFamilies.push(...anchors);if(samples.length<3)samples.push({a:anchors.slice(),negative:ng,marks:T});}
  }function combine(i){for(let j=(i===0?first:0);j<(i===0?Math.min(last,opts[i].length):opts[i].length);j++){const U=opts[i][j];let okay=true;
 for(let h=0;h<i;h++)if(!conn[h][i][ids[h]*opts[i].length+j]){okay=false;break;}if(!okay)continue;
 ids[i]=j;anchors[i]=U[0]; const current=Array.from({length:i+1},(_,k)=>opts[k][ids[k]]);
 if(!okay)continue;
 C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];
 if(good(C)){
  let ok=true;if(i===1){ng=recover();if(ng.length){const partial=C.filter(x=>x);if(ng.some(u=>C.indexOf(u)>=0&&C.indexOf(u)<12))ok=false;
    for(const v of ng)if(!partial.includes(v))partial.push(v);
    const marked=new Set(partial);for(let a=0;a<partial.length&&ok;a++)for(let b=0;b<a;b++){let w=partial[a]*n+partial[b];if(marked.has(P[w])||marked.has(M[w])){ok=false;break;}}}else ok=false;
  } if(ok){stats[i]++;if(i<3)combine(i+1);else classify();}}
 C[labels[i][0]]=C[labels[i][1]]=0;}}
 combine(0);return {mask,mode,first,last:Math.min(last,opts[0].length),single_opts:opts.map(x=>x.length),pairs:paircounts,prefix:stats,geometric:ord,augmented:originalFamilies.length/4,samples,raw:originalFamilies};};
const borderOne=function scan({mask,Y,B,F,radical,variables,gr,target},first=0,last=1000,mode=1){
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
 const lambda=(r,v)=>r.reduce((s,k,j)=>s+k*V[v][j],0)%3;
 if(gr!==5||target!==2||radical.length!==1)throw Error('rank-five specialization');
 for(let i=0;i<4;i++){const {p,q,sg,delta,d,shift}=variables[i];labels.push([p,q]);let list=[];
  for(let x=1;x<n;x++){let v=A[x*n+shift],w=lambda(radical[0],v),di=(d+f[v*n+v])%3;if((!mode&&w)||(mode&&!w&&di))continue;
   C[p]=ray[x];C[q]=ray[A[delta*n+(sg===1?x:neg[x])]];
   if(C[q]&&good(C))list.push([x,C[p],C[q],v,w,di,w?2*w*di%3:0]);}
  C[p]=C[q]=0;opts.push(list);
 }
 const conn=Array.from({length:4},()=>Array(4)),paircounts=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const table=new Uint8Array(opts[i].length*opts[j].length);conn[i][j]=table;let total=0;
  for(let ai=0;ai<opts[i].length;ai++){const u=opts[i][ai];C[labels[i][0]]=u[1];C[labels[i][1]]=u[2];for(let bi=0;bi<opts[j].length;bi++){const v=opts[j][bi], dot=f[u[3]*n+v[3]];
   if(mode&&((!v[4]&&!u[4]&&dot)||(v[4]&&u[4]&&(u[4]*v[6]+v[4]*u[6]+2*dot)%3)))continue;
   C[labels[j][0]]=v[1];C[labels[j][1]]=v[2];
   if(good(C)){table[ai*opts[j].length+bi]=1;total++;}}
   C[labels[j][0]]=C[labels[j][1]]=0;}C[labels[i][0]]=C[labels[i][1]]=0;paircounts.push(total);
 }
 const anchors=[0,0,0,0],ids=[0,0,0,0],stats=[0,0,0,0];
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
    for(let ra=0;ra<6;ra++)for(let rb=0;rb<=ra;rb++)if((V[out[0]][ra]*V[out[0]][rb]+V[out[1]][ra]*V[out[1]][rb]+V[out[2]][ra]*V[out[2]][rb])%3!==G[ra][rb])return [];return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }return [];
  }
  const originalFamilies=[],samples=[];let ord=0;function classify(){
   const T=C.slice(),ng=recover();if(!ng.length)return;ord++;
   for(let u of ng){const j=T.indexOf(u);if(j<0)T.push(u);else if(j<12)return;}
   if(good(T)){originalFamilies.push(...anchors);if(samples.length<3)samples.push({a:anchors.slice(),negative:ng,marks:T});}
  }function combine(i){for(let j=(i===0?first:0);j<(i===0?Math.min(last,opts[i].length):opts[i].length);j++){const U=opts[i][j];let okay=true;
 for(let h=0;h<i;h++)if(!conn[h][i][ids[h]*opts[i].length+j]){okay=false;break;}if(!okay)continue;
 ids[i]=j;anchors[i]=U[0]; const current=Array.from({length:i+1},(_,k)=>opts[k][ids[k]]);
 if(mode){
  const have=current.find(o=>o[4]);if(i===3&&!have)continue;
  if(have)for(let u of current)if(!u[4]){const l=f[u[3]*n+have[3]]*have[4]%3;
   if(current.some(v=>v[4]&&v[4]*l%3!==f[v[3]*n+u[3]])){okay=false;break;}}
 }else if(i>=2){
  const t=i+1,mat=current.map((u,k)=>current.map((v,j)=>k===j?u[5]:f[u[3]*n+v[3]]));let rk=0;
  for(let col=0;col<t&&rk<t;col++){let k=rk;while(k<t&&!mat[k][col])k++;if(k===t)continue;[mat[k],mat[rk]]=[mat[rk],mat[k]];const div=mat[rk][col];for(let y=rk+1;y<t;y++){const d=mat[y][col]*div;for(let z=col;z<t;z++)mat[y][z]=(mat[y][z]+12-d*mat[rk][z])%3;}rk++;}
  if(rk>2||(i===3&&rk!==2))okay=false;
 }
 if(!okay)continue;
 C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];
 if(good(C)){stats[i]++;if(i<3)combine(i+1);else classify();}
 C[labels[i][0]]=C[labels[i][1]]=0;}}
 combine(0);return {mask,mode,first,last:Math.min(last,opts[0].length),single_opts:opts.map(x=>x.length),pairs:paircounts,prefix:stats,geometric:ord,augmented:originalFamilies.length/4,samples,raw:originalFamilies};};
const borderTwo=function scan({mask,Y,B,F,radical,variables,gr,target},first=0,last=1000,mode=1){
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
 const lambda=(r,v)=>r.reduce((s,k,j)=>s+k*V[v][j],0)%3;
 if(gr!==4||target!==2||radical.length!==2||variables[3].d)throw Error('rank-four specialization');const axis=[[0,0],[1,0],[0,1],[1,1],[1,2]][mode];
 for(let i=0;i<4;i++){const {p,q,sg,delta,d,shift}=variables[i];labels.push([p,q]);let list=[];
  for(let x=1;x<n;x++){let v=A[x*n+shift],w0=lambda(radical[0],v),w1=lambda(radical[1],v),w=axis[0]?w0:w1,di=(d+f[v*n+v])%3;
 if(d&&(mode?((axis[0]*w1+2*axis[1]*w0)%3||(!w&&di)):(w0||w1)))continue;
   C[p]=ray[x];C[q]=ray[A[delta*n+(sg===1?x:neg[x])]];
   if(C[q]&&good(C))list.push([x,C[p],C[q],v,w,di,w?2*w*di%3:0]);}
  C[p]=C[q]=0;opts.push(list);
 }
 const conn=Array.from({length:4},()=>Array(4)),paircounts=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const table=new Uint8Array(opts[i].length*opts[j].length);conn[i][j]=table;let total=0;
  for(let ai=0;ai<opts[i].length;ai++){const u=opts[i][ai];C[labels[i][0]]=u[1];C[labels[i][1]]=u[2];for(let bi=0;bi<opts[j].length;bi++){const v=opts[j][bi], dot=f[u[3]*n+v[3]];
   if(j<3&&mode&&((!v[4]&&!u[4]&&dot)||(v[4]&&u[4]&&(u[4]*v[6]+v[4]*u[6]+2*dot)%3)))continue;
   C[labels[j][0]]=v[1];C[labels[j][1]]=v[2];
   if(good(C)){table[ai*opts[j].length+bi]=1;total++;}}
   C[labels[j][0]]=C[labels[j][1]]=0;}C[labels[i][0]]=C[labels[i][1]]=0;paircounts.push(total);
 }
 const anchors=[0,0,0,0],ids=[0,0,0,0],stats=[0,0,0,0];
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
    for(let ra=0;ra<6;ra++)for(let rb=0;rb<=ra;rb++)if((V[out[0]][ra]*V[out[0]][rb]+V[out[1]][ra]*V[out[1]][rb]+V[out[2]][ra]*V[out[2]][rb])%3!==G[ra][rb])return [];return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }return [];
  }
  let ng=[];const originalFamilies=[],samples=[];let ord=0;function classify(){
   const T=C.slice();if(!ng.length)throw Error("missing factors");ord++;
   for(let u of ng){const j=T.indexOf(u);if(j<0)T.push(u);else if(j<12)return;}
   if(good(T)){originalFamilies.push(...anchors);if(samples.length<3)samples.push({a:anchors.slice(),negative:ng,marks:T});}
  }function combine(i){for(let j=(i===0?first:0);j<(i===0?Math.min(last,opts[i].length):opts[i].length);j++){const U=opts[i][j];let okay=true;
 for(let h=0;h<i;h++)if(!conn[h][i][ids[h]*opts[i].length+j]){okay=false;break;}if(!okay)continue;
 ids[i]=j;anchors[i]=U[0]; const current=Array.from({length:i+1},(_,k)=>opts[k][ids[k]]);
 if(i<3&&mode){
  const have=current.find(o=>o[4]);if(i===2&&!have)continue;
  if(have)for(let u of current)if(!u[4]){const l=f[u[3]*n+have[3]]*have[4]%3;
   if(current.some(v=>v[4]&&v[4]*l%3!==f[v[3]*n+u[3]])){okay=false;break;}}
 }else if(!mode&&i===2){
  const t=i+1,mat=current.map((u,k)=>current.map((v,j)=>k===j?u[5]:f[u[3]*n+v[3]]));let rk=0;
  for(let col=0;col<t&&rk<t;col++){let k=rk;while(k<t&&!mat[k][col])k++;if(k===t)continue;[mat[k],mat[rk]]=[mat[rk],mat[k]];const div=mat[rk][col];for(let y=rk+1;y<t;y++){const d=mat[y][col]*div;for(let z=col;z<t;z++)mat[y][z]=(mat[y][z]+12-d*mat[rk][z])%3;}rk++;}
  if(rk>2||(i===3&&rk!==2))okay=false;
 }
 if(!okay)continue;
 C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];
 if(good(C)){
 let ok=true;if(i===2){ng=recover();if(ng.length){const partial=C.filter(x=>x);
  if(ng.some(v=>C.indexOf(v)>=0&&C.indexOf(v)<12))ok=false;
  for(const a of ng)if(!partial.includes(a))partial.push(a);const seen=new Set(partial);
  for(let i0=0;i0<partial.length&&ok;i0++)for(let j0=0;j0<i0;j0++){let k=partial[i0]*n+partial[j0];if(seen.has(P[k])||seen.has(M[k])){ok=false;break;}}
 }else ok=false;}
 if(ok){stats[i]++;if(i<3)combine(i+1);else classify();}}
 C[labels[i][0]]=C[labels[i][1]]=0;}}
 combine(0);return {mask,mode,first,last:Math.min(last,opts[0].length),single_opts:opts.map(x=>x.length),pairs:paircounts,prefix:stats,geometric:ord,augmented:originalFamilies.length/4,samples,raw:originalFamilies};};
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
const runSection=function runPhysicalSection(d,raw,g,partner){const stats=[0,0,0,0,0,0],exceptions=[];for(let i=0;i<raw.length;i+=4){const a=raw.slice(i,i+4),v=g.material(d,a),s=g.sections(v);stats[0]++;stats[1]+=s.inside.length;stats[2]+=s.cap;stats[3]+=s.kept.length;const rr=[];for(const ext of s.kept){const [n,gg]=partner(v,[...v.C,...ext],[...s.weights,...ext.map(()=>3)],g);stats[4]+=n;stats[5]+=gg.length;if(gg.length)rr.push([ext,gg]);}if(s.inside.length||rr.length)exceptions.push([a,s.inside,rr]);}return {stats,exceptions};};
function finishZero(d,raw,g,partner){const stats=[0,0,0,0,0,0],exceptions=[],lengths={},insideCheck=(v)=>{const {P,M,R}=g,C=v.C,covered=Array.from({length:4},()=>new Uint8Array(19)),o=new Uint8Array(729),bad=new Uint8Array(729);for(const b of v.B)for(let i=0;i<4;i++)for(let j=0;j<i;j++){const u=b[i],w=b[j];if(u<4)covered[u][w]=1;if(w<4)covered[w][u]=1;o[P[C[u]*729+C[w]]]=o[M[C[u]*729+C[w]]]=1;}for(let h=0;h<4;h++)for(let j=4;j<C.length;j++)if(!covered[h][j])o[P[C[h]*729+C[j]]]=o[M[C[h]*729+C[j]]]=1;bad.set(o);for(let i=0;i<C.length;i++){bad[C[i]]=1;for(let j=0;j<i;j++)bad[P[C[i]*729+C[j]]]=bad[M[C[i]*729+C[j]]]=1;}for(const t of R)if(!bad[t])for(const c of C){if(o[P[t*729+c]]||o[M[t*729+c]]){bad[t]=1;break;}}return R.filter(x=>!bad[x]);};let abstract=0;for(let i=0;i<raw.length;i+=4){const a=raw.slice(i,i+4),v=g.material(d,a);lengths[v.C.length]=(lengths[v.C.length]||0)+1;const B=v.B,hp=B.filter(b=>b.slice(2).every(t=>t>=12));if(v.C.length===19&&hp.length===2){const inside=insideCheck(v);abstract++;stats[0]++;stats[1]+=inside.length;if(inside.length)exceptions.push([a,inside,[]]);continue;}const out=runSection(d,a,g,partner);out.stats.forEach((x,i)=>stats[i]+=x);exceptions.push(...out.exceptions);}return {stats,exceptions,abstract,lengths};}
function matchingOrbits(items){const n=729,neg=new Uint16Array(n),ray=new Uint16Array(n),A=new Uint16Array(n*n);for(let a=0;a<n;a++)for(let b=0;b<n;b++)A[a*n+b]=(a%3+b%3)%3+3*A[(a/3|0)*n+(b/3|0)];for(let a=0;a<n;a++){neg[a]=A[a*n+a];ray[a]=Math.min(a,neg[a]);}
const perms=a=>a.length?a.flatMap((v,j)=>perms(a.filter((_,i)=>i!==j)).map(q=>[v,...q])):[[]],ps=perms([0,1,2,3]),classes=[],ci=new Map(),witnesses=[],cache=new Map(),pw=[1,3,9,27,81,243],small=(a,b)=>a-b;
function maps(V,B,w){const out=[];let bestShape=null;for(const s of ps){const blocks=[[s[0],s[1]],[s[2],s[3]]].map(([a,b])=>B.find(p=>p.includes(a)&&p.includes(b)));for(let am=0;am<2;am++)for(let bm=0;bm<2;bm++){
 const verts=[],dst=[];for(let k=0;k<2;k++){const [a,b]=s.slice(2*k,2*k+2),marks=blocks[k].filter(t=>t>=4),[u,v]=k?bm?marks.slice().reverse():marks:am?marks.slice().reverse():marks,ids=[a,b,u].map(i=>V[i]);let signs=null;for(let h=0;h<4;h++){const x=[ids[0],h&1?neg[ids[1]]:ids[1],h&2?neg[ids[2]]:ids[2]];if(ray[A[A[x[0]*n+x[1]]*n+x[2]]]===V[v])signs=x;}if(!signs)throw Error('no signed quadrangle frame');verts.push(...signs);dst.push(...pw.slice(3*k,3*k+3));}
 const pre=new Uint16Array(n);let values=[0];for(let i=0;i<6;i++){const vv=verts[i],a=dst[i],prev=values.slice();for(const x of prev)for(const [u,b] of [[vv,a],[neg[vv],2*a]]){const y=A[x*n+u];if(pre[y])throw Error('not invertible');values.push(y);pre[y]=pre[x]+b;}}if(new Set(values).size!==729)throw Error('no six-frame');for(let sign=0;sign<2;sign++){const f=t=>{let a=pre[t];return sign?a%27+27*neg[a/27|0]:a;},im=V.map(t=>ray[f(t)]),pts=[4,1,2,3].flatMap(t=>im.filter((_,i)=>w[i]===t).sort(small)),labels=im.map(x=>pts.indexOf(x)),bb=B.map(b=>b.map(i=>labels[i]).sort(small)).sort((a,b)=>a.join(',').localeCompare(b.join(','))),key=JSON.stringify([pts,bb]);if(bestShape!==null&&key>bestShape)continue;if(key!==bestShape){out.length=0;bestShape=key;}out.push({key,pts,bb,labels,linear:pw.map(f)});}
 }}return out;}
for(const it of items){const {V,B,w,E,origin}=it,ck=JSON.stringify([V,B,w]);if(!cache.has(ck))cache.set(ck,maps(V,B,w));let best=null,top=null,edges;for(const m of cache.get(ck)){const ee=E.map(e=>e.map(i=>m.labels[i]).sort(small)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]),k=m.key+JSON.stringify(ee);if(best===null||k<best){best=k;top=m;edges=ee;}}if(!ci.has(best)){ci.set(best,classes.length);const sat=[0,1,2,3,...[15,16,17,18].filter(i=>top.bb.every(b=>!b.includes(i)))];classes.push({V:top.pts,B:top.bb,sat,E:edges,multiplicity:0});}let idx=ci.get(best);classes[idx].multiplicity++;witnesses.push({origin,idx,linear:top.linear});}return {classes,witnesses};}
import { readFileSync,writeFileSync } from "node:fs";
const [sourcePath,outPath]=process.argv.slice(2);
if(!sourcePath||!outPath)throw Error("usage: node mixed-rank-six.mjs standard-ten.txt output.json");
const src=readFileSync(sourcePath,"utf8"),g=sixGeometry(),results=[],items=[];
const specs=[[0,[0,1,2,3,4,5,6,7],0],[6,[0,1,6,7],0],[1,[0,3,5,6],2],[2,[0,1,2,3,4,5,6,7],2],[11,[0,1,2,3,4,5,6,7],1]];
for(const [layout,masks,kind] of specs)for(const d of prepare(src,layout).filter(r=>masks.includes(r.mask))){const modes=kind===0?[1]:kind===1?[0,1]:[0,1,2,3,4],scans=modes.map(m=>([borderZero,borderOne,borderTwo][kind])(d,0,1000,m)),raw=scans.flatMap(r=>r.raw);
 const sec=kind===0&&layout===6?finishZero(d,raw,g,partnerGeometry):runSection(d,raw,g,partnerGeometry);
 results.push({layout,mask:d.mask,kind,scan:scans.map(({raw,samples,...r})=>r),section:sec});
 for(const [a,inside,exs] of sec.exceptions){if(inside.length)throw Error("unexpected internal candidates");const v=g.material(d,a);for(const [extra,graphs] of exs){const V=[...v.C,...extra],w=V.map((z,i)=>i<4?4:i<12?1:v.negative.includes(z)?2:3);for(let j=0;j<graphs.length;j++)items.push({V,w,B:v.B,E:graphs[j],origin:[layout,d.mask,...a,extra,j]});}}
}
items.sort((a,b)=>(a.origin[0]===11?0:1)-(b.origin[0]===11?0:1));
const matching=matchingOrbits(items);
writeFileSync(outPath,JSON.stringify({results,matching})+"\n");
