function prepare(source,selected){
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
}
function originalTuples(old,nw,raw){const n=729,p=[1,3,9,27,81,243],pow=[...p,729,2187,6561,19683],A=new Uint16Array(n*n),neg=new Uint16Array(n),dig=(x,j)=>Math.floor(x/pow[j])%3;for(let i=0;i<n;i++){for(let j=0;j<n;j++)A[i*n+j]=(i%3+j%3)%3+3*A[(i/3|0)*n+(j/3|0)];neg[i]=A[i*n+i];}
 const oldLow=old.basis.slice(0,6).map(i=>nw.Y[i]);if(oldLow.some(x=>x>=n))throw Error('complement changed');let vals=[0],T=new Uint16Array(n);for(let i=0;i<6;i++){const im=oldLow[i];for(const x of vals.slice())for(const [j,t] of [[im,p[i]],[neg[im],2*p[i]]]){const c=A[x*n+j];T[c]=T[x]+t;vals.push(c);}}if(new Set(vals).size!==729)throw Error('coordinate transformation singular');
 const forms=old.basis.slice(6).map(z=>nw.Y[z]),tuples=[];for(let off=0;off<raw.length;off+=4){const v=forms.map(y=>{let t=y%729;for(let j=0;j<4;j++){const s=dig(y,6+j),u=raw[off+j];if(s)t=A[t*n+(s===1?u:neg[u])];}return T[t];});tuples.push(v.join(','));}return tuples.sort();}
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
const originalPrepare=function prepare(source,selected){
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
};
import {readFileSync,writeFileSync} from "node:fs";
const [path,out]=process.argv.slice(2);if(!out)throw Error("usage: node verify-mixed-frames.mjs standard-ten.txt output.json");const src=readFileSync(path,"utf8"),rows=[];
const specs=[[0,[0,1,2,3,4,5,6,7],0],[6,[0,1,6,7],0],[11,[0,1,2,3,4,5,6,7],1],[1,[0,3,5,6],2],[2,[0,1,2,3,4,5,6,7],2]];for(const [layout,masks,kind] of specs){const alt=prepare(src,layout),orig=originalPrepare(src,layout);for(const mask of masks){const a=alt.find(d=>d.mask===mask),d=orig.find(d=>d.mask===mask),f=[borderZero,borderOne,borderTwo][kind],modes=kind===0?[1]:kind===1?[0,1]:[0,1,2,3,4],oo=modes.map(m=>f(d,0,1000,m)),rr=modes.map(m=>f(a,0,1000,m)),x=originalTuples(d,d,oo.flatMap(o=>o.raw)),y=originalTuples(d,a,rr.flatMap(o=>o.raw));if(x.length!==y.length||x.some((t,i)=>t!==y[i]))throw Error("inconsistent normalized source "+[layout,mask]);rows.push({kind,layout,mask,original:x.length,alternate:y.length,second_counts:rr.map(o=>[o.geometric,o.augmented]),identical:true});}}
writeFileSync(out,JSON.stringify(rows)+"\n");
