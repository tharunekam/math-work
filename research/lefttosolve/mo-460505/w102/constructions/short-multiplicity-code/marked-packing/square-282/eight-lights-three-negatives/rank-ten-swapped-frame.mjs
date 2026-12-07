import fs from "node:fs";
function prepare(source,selected){
 const input=source.trim().split(/\s+/).map(Number),pows=Array.from({length:11},(_,i)=>3**i),dig=(x,i)=>Math.floor(x/pows[i])%3,decode=(x,n)=>pows.slice(0,n).map((_,j)=>dig(x,j)),encode=r=>r.reduce((s,t,j)=>s+pows[j]*(t%3),0);
 const mod=x=>(x%3+3)%3,inv=M=>{const n=M.length;if(M.some(r=>r.length!==n))throw Error('not square');const E=M.map((r,i)=>[...r,...M.map((_,j)=>Number(i===j))]);let dd=1;
  for(let j=0;j<n;j++){let a=j;while(a<n&&!E[a][j])a++;if(a===n)return [null,0];if(a!==j){[E[a],E[j]]=[E[j],E[a]];dd=3-dd;}const t=E[j][j];dd=dd*t%3;E[j]=E[j].map(x=>x*t%3);for(let i=0;i<n;i++)if(i!==j&&E[i][j]){const k=E[i][j];E[i]=E[i].map((x,h)=>mod(x-k*E[j][h]));}}return [E.map(r=>r.slice(n)),dd]};
 const times=(M,v)=>M.map(r=>mod(r.reduce((a,x,j)=>a+x*v[j],0)));
 const data=[];for(let at=0;at<input.length;){const [layout,mask,n,rank,disc]=input.slice(at,at+5);at+=5;let B=[];for(let a=0;a<6;a++){B.push(input.slice(at,at+4));at+=4;}let V=input.slice(at,at+n);at+=n;if(layout!==selected)continue;
  const fixed=B.filter(b=>b.slice(2).every(i=>i<12)).reverse(),rest=B.filter(b=>!fixed.includes(b)).reverse(),params=rest.map(b=>b.slice(2).find(i=>i<12));if(fixed.length!==2||new Set(fixed.flat()).size!==8||params.length!==4||params.some(i=>i==null))throw Error('unrecognized double planes');
  let basis=[fixed[0][0],fixed[0][1],fixed[0][3],fixed[1][0],fixed[1][1],fixed[1][3],...params];const X=Array.from({length:10},(_,i)=>basis.map(j=>dig(V[j],i))),[T]=inv(X);if(!T)throw Error('basis');const Y=V.map(v=>encode(times(T,decode(v,10))));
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
  for(let x=1;x<n;x++){const g=f[x*n+x];C[p]=ray[x];C[q]=ray[A[v*n+(sg===1?x:neg[x])]];if(C[q]&&good(C))list.push([x,C[p],C[q],g]);}
  C[p]=C[q]=0;opts.push(list);
 }
 const mplus=x=>(x+1)%3;const conn=Array.from({length:4},()=>Array(4));const paircounts=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){const table=new Uint8Array(opts[i].length*opts[j].length);conn[i][j]=table;let total=0;for(let a=0;a<opts[i].length;a++){let U=opts[i][a];C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];for(let b=0;b<opts[j].length;b++){let v=opts[j][b];if((mplus(U[3])*mplus(v[3])+2*f[U[0]*n+v[0]]**2)%3)continue;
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
    for(let ra=0;ra<6;ra++)for(let rb=0;rb<=ra;rb++)if((V[out[0]][ra]*V[out[0]][rb]+V[out[1]][ra]*V[out[1]][rb]+V[out[2]][ra]*V[out[2]][rb])%3!==G[ra][rb])return [];return out.map(x=>ray[x]).sort((a,b)=>a-b);
   }return [];
  }
  const originalFamilies=[],samples=[];let ord=0;function classify(){
   const T=C.slice(),ng=recover();if(!ng.length)return;ord++;
   for(let u of ng){const j=T.indexOf(u);if(j<0)T.push(u);else if(j<12)return;}
   if(good(T)){originalFamilies.push(...anchors);if(samples.length<3)samples.push({a:anchors.slice(),negative:ng,marks:T});}
  }function combine(i){for(let j=(i===0?first:0);j<(i===0?Math.min(last,opts[i].length):opts[i].length);j++){const U=opts[i][j];let okay=true;
 for(let h=0;h<i;h++)if(!conn[h][i][ids[h]*opts[i].length+j]){okay=false;break;}
 if(!okay)continue;
 const xs=[...anchors.slice(0,i),U[0]],d=xs.length,gg=(a,b)=>(f[xs[a]*n+xs[b]]+Number(a===b))%3;
 for(let row=0;row<d;row++)for(let col=0;col<d;col++)for(let z=0;z<d;z++)if((gg(row,col)*gg(z,z)+2*gg(row,z)*gg(col,z))%3)okay=false;
 if(!okay)continue;
 ids[i]=j;anchors[i]=U[0];C[labels[i][0]]=U[1];C[labels[i][1]]=U[2];
 if(good(C)){stats[i]++;if(i<3)combine(i+1);else classify();}
 C[labels[i][0]]=C[labels[i][1]]=0;}}
 combine(0);return {mask,first,last:Math.min(last,opts[0].length),single_opts:opts.map(x=>x.length),pairs:paircounts,prefix:stats,geometric:ord,augmented:originalFamilies.length/4,samples,raw:originalFamilies};}
function unchange(old,nw,y){
 const p=[1,3,9,27,81,243],dig=(x,j)=>Math.floor(x/p[j])%3,mod=x=>(x%3+3)%3;
 const H=Array.from({length:6},(_,row)=>[...old.basis.slice(0,6).map(i=>dig(nw.Y[i],row)),...p.map((_,j)=>+(j===row))]);
 for(let j=0;j<6;j++){let k=j;while(k<6&&!H[k][j])k++;if(k===6)throw Error('basis singular');[H[j],H[k]]=[H[k],H[j]];let s=H[j][j];H[j]=H[j].map(x=>mod(x*s));
 for(let i=0;i<6;i++)if(i!==j){let t=H[i][j];H[i]=H[i].map((x,a)=>mod(x-t*H[j][a]));}}
 const re=old.basis.slice(6).map(ii=>nw.basis.indexOf(ii)-6);
 return old.basis.slice(6).map((_,j)=>H.reduce((a,r,i)=>a+p[i]*mod(r.slice(6).reduce((s,v,k)=>s+v*dig(y[re[j]],k),0)),0));
}
const original=[{"layout":12,"mask":0,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,702,6561,19683,1514,4538,13182,39534],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,2,2],[0,0,0,2,0,2],[0,0,0,2,2,0]]},{"layout":12,"mask":1,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,702,6561,19683,1514,4538,13182,39531],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,2,2],[0,0,0,2,0,2],[0,0,0,2,2,0]]},{"layout":12,"mask":2,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,702,6561,19683,1514,4538,13179,39534],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,2,2],[0,0,0,2,0,2],[0,0,0,2,2,0]]},{"layout":12,"mask":3,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,702,6561,19683,1514,4538,13179,39531],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,2,2],[0,0,0,2,0,2],[0,0,0,2,2,0]]},{"layout":12,"mask":4,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,621,6561,19683,1514,4538,13182,39534],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,1,2],[0,0,0,1,0,1],[0,0,0,2,1,0]]},{"layout":12,"mask":5,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,621,6561,19683,1514,4538,13182,39531],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,1,2],[0,0,0,1,0,1],[0,0,0,2,1,0]]},{"layout":12,"mask":6,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,621,6561,19683,1514,4538,13179,39534],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,1,2],[0,0,0,1,0,1],[0,0,0,2,1,0]]},{"layout":12,"mask":7,"basis":[0,3,6,1,2,8,4,5,10,11],"Y":[1,27,81,3,729,2187,9,26,243,621,6561,19683,1514,4538,13179,39531],"B":[[0,3,6,7],[1,2,8,9],[0,1,4,12],[0,2,5,13],[1,3,10,14],[2,3,11,15]],"F":[[0,2,2,0,0,0],[2,0,2,0,0,0],[2,2,0,0,0,0],[0,0,0,0,1,2],[0,0,0,1,0,1],[0,0,0,2,1,0]]}];
const alternate=prepare(fs.readFileSync(new URL('./standard-ten.txt',import.meta.url),'utf8'),12);
const expected=JSON.parse(fs.readFileSync(new URL('./rank-ten-direct-census.json',import.meta.url),'utf8'));
for (let i=0;i<8;i++){
  const alt=scan(alternate[i],0,1000),seen=new Set(),published=new Set(expected.masks[i].cores.map(r=>r.slice(0,4).join(',')));
  for(let j=0;j<alt.raw.length;j+=4)seen.add(unchange(original[i],alternate[i],alt.raw.slice(j,j+4)).join(','));
  if(seen.size!==published.size||![...seen].every(x=>published.has(x)))throw Error('Physical tuples differ');
  console.log(i,alt.single_opts,alt.geometric,seen.size,'set equality');
}
