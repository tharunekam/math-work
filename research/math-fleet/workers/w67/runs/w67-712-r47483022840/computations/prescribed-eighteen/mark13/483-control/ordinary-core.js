function markModel(n,word){
 const V=Array.from({length:n},(_,i)=>i),triples=[],fac=new Uint8Array(1<<n),degree=V.map(()=>0);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   if(word[triples.length]==='1'){fac[1<<i|1<<j|1<<k]=1;for(const v of[i,j,k])degree[v]++;}triples.push([i,j,k]);
 }
 return {V,triples,fac,degree,q:degree.reduce((a,b)=>a+b,0)/3};
}
function flagModel(M,oo){const {V,fac,degree,q}=M,N=V.filter(i=>!oo.includes(i)),S=q-331;
 const nn=N.map(i=>N.map(j=>i===j?0:oo.reduce((s,z,k)=>s|(fac[1<<i|1<<j|1<<z]<<k),0)));
 const pp=[[0,1],[0,2],[1,2]],pair=pp.map(([a,b])=>1<<a|1<<b);
 const no=pp.map(([a,b])=>N.map(i=>fac[1<<i|1<<oo[a]|1<<oo[b]]));
 let d=0;for(let t=0;t<N.length;t++)for(let j=0;j<t;j++)for(let k=0;k<j;k++)d+=fac[1<<N[t]|1<<N[j]|1<<N[k]];
 const b=no.flat().reduce((s,x)=>s+x,0),ooo=fac[oo.reduce((s,v)=>s|1<<v,0)],cap=d-b-2*ooo-147+S;
 const inside=[];for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)if(fac[1<<N[i]|1<<N[j]|1<<N[k]])inside.push([i,j,k]);return {q,N,oo,nn,no,pp,pair,d,b,ooo,cap,inside,delta:N.map(v=>degree[v]-61),mu:oo.map(v=>degree[v])};
}
function checkCover(M,opt={}){const {q,nn,no,pp,pair,cap,delta,mu,ooo}=M,hered=!!opt.hered,level=opt.level||1,limit=opt.limit||2000000;
 const R=13,pc=[0,1,1,2,1,2,2,3],caph=cap+(hered?1:0),values=Array(R).fill(-1),holes=Array(R).fill(0),stat={nodes:0,leaves:0,feasible:false,timeout:false},bits=Array.from({length:R},(_,i)=>1<<i);
 if(delta.some(v=>v<0)||caph<0)return stat;
 const domain=delta.map(a=>Array.from({length:8},(_,b)=>b).filter(b=>pc[b]<=a).sort((a,b)=>pc[b]-pc[a]||a-b));
 function complete(hh){
  if(level===1)return mu.every((old,z)=>values.reduce((a,b)=>a+Number(!(b>>z&1)),0)>=65-old);
  let total=0;const by=[0,0,0],both=Array(3).fill(0),maxCOO=Array(3).fill(0);
  for(let i=0;i<R;i++){total+=pc[values[i]];for(let z=0;z<3;z++)by[z]+=(values[i]>>z)&1;}
  for(let t=0;t<3;t++){for(let i=0;i<R;i++)if(no[t][i]&&!(pair[t]&values[i]))both[t]++;
    maxCOO[t]=hered?Math.max(0,2-both[t]):(both[t]?0:2);}
  let upper=maxCOO.reduce((a,b)=>a+b,0);if(!hered&&ooo)upper=Math.min(upper,4);
  if(q+169-total-hh+upper<484)return false;
  for(let z=0;z<3;z++)if(mu[z]+26-by[z]+maxCOO.reduce((s,v,t)=>s+(pair[t]>>z&1?v:0),0)<82)return false;
  if(opt.terminal&&!opt.terminal(M,values.slice(),hh))return false;return true;
 }
 function recurse(left,hh){
  if(++stat.nodes>limit){stat.timeout=true;return true;}if(!left){stat.leaves++;if(complete(hh)){stat.feasible=true;stat.B=values.slice();return true;}return false;}
  let pivot=-1,cb=null,globLow=0;const fixed=[],mins=Array(R).fill(0);
  for(let i=0;i<R;i++)if(values[i]>=0)fixed.push(i);
  for(let i=0;i<R;i++)if(left&bits[i]){
    let best=15,all=-1;const opts=[];
    for(const b of domain[i]){let cost=0,req=0;for(const j of fixed)if(nn[i][j]&~(b|values[j])){cost++;req|=bits[j];if(holes[j]+pc[values[j]]>=delta[j]){cost=100;break;}}
      if(pc[b]+cost>delta[i]||hh+cost>caph)continue;opts.push([b,req,cost]);all&=req;best=Math.min(best,cost);}
    if(!opts.length)return false;globLow+=best;
    for(const j of fixed)if(all&bits[j])mins[j]++;
    if(cb===null||opts.length<cb.length){pivot=i;cb=opts;}
  }
  if(hh+globLow>caph||fixed.some(j=>holes[j]+pc[values[j]]+mins[j]>delta[j]))return false;
  for(const [b,req,cost] of cb){values[pivot]=b;holes[pivot]=cost;for(const j of fixed)if(req&bits[j])holes[j]++;
   if(recurse(left^bits[pivot],hh+cost))return true;
   for(const j of fixed)if(req&bits[j])holes[j]--;holes[pivot]=0;values[pivot]=-1;}
  return false;
 }
 recurse((1<<R)-1,0);return stat;
}
function colouredSpokes(flag,B,hered,limit=150000,terminal=null){
 const {q,nn,no,ooo,pp,pair,delta,mu}=flag,R=13,base=Array(R).fill(0),dom=Array.from({length:R},()=>[]),cm=Array.from({length:R},()=>Array(R).fill(false));
 const pc=[0,1,1,2,1,2,2,3],cols=[0,1,1,2],M=Array(R).fill(null);
 let h0=0,sumB=B.reduce((s,x)=>s+pc[x],0);
 for(let i=0;i<R;i++){for(let j=0;j<i;j++){if(nn[i][j]&~(B[i]|B[j])){base[i]++;base[j]++;h0++;cm[i][j]=cm[j][i]=true;}}
  for(let t=0;t<64;t++){let rb=0,bb=0,z=0,mask=0;for(let k=0;k<3;k++){const a=t>>(2*k)&3;rb|=(a&1)<<k;bb|=(a>>1)<<k;if(a!==3)mask|=1<<k;if(a===0)z++;}if(mask===B[i])dom[i].push({rb,bb,z,t});}}
 const slack=delta.map((d,i)=>d-pc[B[i]]-base[i]);const g=q+169-sumB-h0-484,stat={nodes:0,timeout:false,accept:false};
 if(slack.some(x=>x<0)||g+6<0)return stat;
 function shared(i,k){const row=M[i],mask=pair[k];if(!row)return B[i]&mask?0:3;return (((row.rb&mask)===mask)?1:0)|(((row.bb&mask)===mask)?2:0);}
 function ooBound(){ const losses=[],hits=[]; const sp=Array(3).fill(0);for(let i=0;i<R;i++)for(let z=0;z<3;z++)sp[z]+=M[i]?((M[i].rb>>z)&1)+((M[i].bb>>z)&1):(B[i]>>z&1?1:2);
  const choices=[];for(let k=0;k<3;k++){const counts=[0,0,0,0];for(let i=0;i<R;i++)if(no[k][i])counts[shared(i,k)]++;
   const c=[],lossesK=[],hitsK=[];for(let x=0;x<4;x++){const loss=(x&1?counts[1]:0)+(x&2?counts[2]:0)+(x?counts[3]:0);lossesK[x]=loss;hitsK[x]=Array.from({length:R},(_,i)=>Number(no[k][i]&&((shared(i,k)&x)!==0)));c[x]=!hered&&loss?-1000:cols[x]-loss;}choices.push(c);losses.push(lossesK);hits.push(hitsK);}
  let top=-1000;for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
   const extra=ooo&&(a&b&c)?1:0;if(!hered&&extra)continue;const l=[a,b,c];if(losses[0][a]+losses[1][b]+losses[2][c]+extra>q-331)continue;if(mu.some((d,z)=>d+sp[z]-extra+choices.reduce((s,v,k)=>s+(pair[k]>>z&1?v[l[k]]:0),0)<82))continue;if(M.some((v,i)=>used[i]+(v?.z||0)+hits[0][a][i]+hits[1][b][i]+hits[2][c][i]>slack[i]))continue;top=Math.max(top,choices[0][a]+choices[1][b]+choices[2][c]-extra);}
  return top;
 }
 function hole(i,j,X,Y){const ms=nn[i][j];return !cm[i][j]&&((ms&X.rb&Y.rb)!==0)&&((ms&X.bb&Y.bb)!==0);}
 const used=Array(R).fill(0);
 function visit(left,charge){
  if(++stat.nodes>limit){stat.timeout=true;return true;}
  const budget=g+ooBound()-charge;if(budget<0)return false;
  if(!left){const A=M.map(v=>v.t);if(terminal){const result=terminal(flag,A,hered);stat.nnNodes=(stat.nnNodes||0)+result.nodes;if(result.timeout){stat.timeout=true;return true;}if(!result.accept)return false;stat.nn=result.sol;}stat.accept=true;stat.assignment=A;return true;}
  let pivot=-1,opts=null,least=0;
  for(let i=0;i<R;i++)if(left>>i&1){let cand=[],lo=30;
   for(const X of dom[i]){let ct=X.z,mask=0;for(let j=0;j<R;j++)if(M[j]&&hole(i,j,X,M[j])){if(used[j]+M[j].z>=slack[j]){ct=100;break;}ct++;mask|=1<<j;}
    if(ct>budget||ct>slack[i])continue;cand.push([X,mask,ct]);lo=Math.min(lo,ct);}
   if(!cand.length)return false;least+=lo;if(!opts||opts.length>cand.length){pivot=i;opts=cand;}}
  if(least>budget)return false;opts.sort((a,b)=>a[2]-b[2]);for(const [X,mask,ct] of opts){used[pivot]=ct-X.z;for(let j=0;j<R;j++)if(mask>>j&1)used[j]++;M[pivot]=X;
   if(visit(left^1<<pivot,charge+ct))return true;M[pivot]=null;for(let j=0;j<R;j++)if(mask>>j&1)used[j]--;used[pivot]=0;}
  return false;
 }visit((1<<R)-1,0);return stat;
}
function colourNN(flag,rows,hered,cutoff=200000){const {N,oo,nn,no,pp,pair,delta,mu,q,ooo,inside}=flag,R=13;
 const bits=x=>(x&1)+(x>>1&1),st=rows.map(t=>[t&3,t>>2&3,t>>4&3]),sp=st.map(r=>r.reduce((s,x)=>s+bits(x),0));const scoreSp=sp.reduce((a,b)=>a+b,0),sumOutside=[0,1,2].map(z=>st.reduce((s,r)=>s+bits(r[z]),0));
 let hs=[],P=[],pidx=Array.from({length:R},()=>Array(R).fill(-1));for(let i=0;i<R;i++)for(let j=i+1;j<R;j++){let mask=3;for(let z=0;z<3;z++)if(nn[i][j]>>z&1)mask&=~(st[i][z]&st[j][z]);pidx[i][j]=pidx[j][i]=P.length;P.push([i,j]);hs.push(mask);}
 const prep=inside.map(([i,j,k])=>[pidx[i][j],pidx[i][k],pidx[j][k]]);
 let nodes=0;const ans={tested:0,accept:false,timeout:false};
 for(let all=0;all<64;all++){const pairCols=[all&3,all>>2&3,all>>4&3],lossI=Array(R).fill(0),lossO=Array(3).fill(0),del=[];let loss3=Number(ooo&&(pairCols[0]&pairCols[1]&pairCols[2])!==0);if(loss3)del.push(oo.slice());for(let k=0;k<3;k++){const [u,v]=pp[k];for(let i=0;i<R;i++)if(no[k][i]&&(pairCols[k]&st[i][u]&st[i][v])){lossI[i]++;lossO[u]++;lossO[v]++;del.push([N[i],oo[u],oo[v]]);}}
  if(del.length>q-331||!hered&&del.length)continue;
  if(mu.some((v,z)=>v+sumOutside[z]+pairCols.reduce((s,C,t)=>s+(pair[t]>>z&1?bits(C):0),0)-lossO[z]-loss3<82))continue;
  const hcap=q-del.length+13+scoreSp+pairCols.reduce((s,x)=>s+bits(x),0)+78-484,room=delta.map((v,i)=>v+sp[i]-6-lossI[i]);
  if(hcap<0||room.some(x=>x<0))continue;const F=hs.map(x=>x|4);ans.tested++;
  function dfs(a){
   if(++nodes>cutoff){ans.timeout=true;return true;}
   for(;;){let changed=false,H=0,inc=Array(R).fill(0);for(let x=0;x<78;x++)if(a[x]===4){H++;inc[P[x][0]]++;inc[P[x][1]]++;}if(H>hcap||inc.some((c,i)=>c>room[i]))return false;
    for(let x=0;x<78;x++)if(a[x]!==4&&(a[x]&4)&&(H===hcap||inc[P[x][0]]===room[P[x][0]]||inc[P[x][1]]===room[P[x][1]])){a[x]&=3;changed=true;}
    for(const tr of prep)for(const col of [1,2]){let f=0,unk=-1;for(const x of tr)if(a[x]===col)f++;else if(a[x]&col)unk=x;if(f===3)return false;if(f===2&&unk!==-1){a[unk]&=~col;if(!a[unk])return false;changed=true;}}
    if(!changed)break;
   }
   let p=-1,max=-1,weight=Array(78).fill(0);for(const tr of prep)for(const col of [1,2])if(tr.every(x=>a[x]&col)){let k=tr.filter(x=>a[x]===col).length;for(const x of tr)weight[x]+=k?3:1;}
   for(let x=0;x<78;x++)if(a[x]&(a[x]-1)){const v=weight[x]+20*Number(!(a[x]&4));if(v>max){p=x;max=v;}}
   if(p<0){ans.accept=true;ans.sol={nnstate:a.map(Number),oo:pairCols.slice(),spoke:rows.slice(),removed:del};return true;}
   for(const col of [1,2,4])if(a[p]&col){const b=a.slice();b[p]=col;if(dfs(b))return true;}return false;
  }
  if(dfs(F))break;
 }ans.nodes=nodes;return ans;
}
module.exports={markModel,flagModel,checkCover,colouredSpokes,colourNN};
