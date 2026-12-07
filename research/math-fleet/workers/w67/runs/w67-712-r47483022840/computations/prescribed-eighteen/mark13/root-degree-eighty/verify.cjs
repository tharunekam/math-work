'use strict';
const fs=require('node:fs'),cp=require('node:child_process'),path=require('node:path'),zlib=require('node:zlib'),assert=require('node:assert/strict');
function lattice(n) {
  const triples=[], points=[], index=new Int16Array(1<<n).fill(-1), count=new Uint8Array(1<<n);
  for(let x=1;x<count.length;x++) count[x]=1+count[x&(x-1)];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++) {
    const m=1<<a|1<<b|1<<c;index[m]=triples.length;triples.push(m);points.push([a,b,c]);
  }
  const other=triples.map((m,i)=>Array.from({length:n},(_,v)=>v).filter(v=>!(m>>v&1))
    .map(v=>points[i].map(p=>index[m^1<<p^1<<v])));
  return {n,triples,points,index,count,other};
}
function attainers(k,raw,e) {
  const {n,triples,points,count}=k,flags=[],stats={parents:raw.length/102,pairs:0,possible:0,tested:0};
  const V=Array.from({length:n},(_,i)=>i);
  for(let id=0;id<stats.parents;id++) {
    const link=V.map(()=>new Uint32Array(n));
    for(let t=0;t<triples.length;t++)if(raw[102*id+(t>>3)]>>(t&7)&1) {
      const [a,b,c]=points[t];link[a][b]|=1<<c;link[a][c]|=1<<b;link[b][a]|=1<<c;
      link[b][c]|=1<<a;link[c][a]|=1<<b;link[c][b]|=1<<a;
    }
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++) {
      stats.pairs++;const c=count[link[a][b]],budget=e-470-c;
      const old=V.filter(i=>i!==a&&i!==b),D=old.map(i=>link[a][i]&link[b][i]),d=D.map(m=>count[m]);
      const M=d.reduce((x,y)=>x+y,0)/2,top=d.slice().sort((x,y)=>y-x);
      if(M-top[0]-top[1]-top[2]>budget)continue;stats.possible++;
      for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let t=j+1;t<16;t++) {
        stats.tested++;const loss=M-d[i]-d[j]-d[t]+(D[i]>>old[j]&1)+(D[i]>>old[t]&1)+(D[j]>>old[t]&1);
        if(loss<budget) throw Error('A retuning exceeds 483.');
        if(loss===budget) flags.push([id,a,b,1<<old[i]|1<<old[j]|1<<old[t],c,loss]);
      }
    }
  }
  return {stats,flags};
}
function describe(k,w) {
  const {n,points,triples,index}=k,d=new Uint8Array(n),c=new Uint8Array(n*n),V=Array.from({length:n},(_,i)=>i);
  const role=V.map(i=>k.unmarked?0:(i<2?0:w[index[3|1<<i]]?1:2));
  for(let t=0;t<triples.length;t++)if(w[t]) {
    const [a,b,h]=points[t];d[a]++;d[b]++;d[h]++;c[n*a+b]++;c[n*b+a]++;c[n*a+h]++;c[n*h+a]++;c[n*b+h]++;c[n*h+b]++;
  }
  const sig=V.map(i=>{const v=V.filter(j=>j!==i).map(j=>(role[j]*400+2*d[j])*20+c[n*i+j]).sort((x,y)=>x-y);
    return String.fromCharCode(role[i]+1,d[i],...v);});
  return {w,c,sig,key:sig.slice().sort().join('|')};
}
function same(k,f,g) {
  const {n,index}=k,V=Array.from({length:n},(_,i)=>i),dom=V.map(i=>V.filter(j=>g.sig[j]===f.sig[i]));
  const order=V.slice().sort((a,b)=>dom[a].length-dom[b].length||a-b),p=Array(n).fill(-1),used=new Uint8Array(n);
  function extend(z) {
    if(z===n)return true;const i=order[z];
    for(const j of dom[i])if(!used[j]) {
      let ok=true;
      for(let x=0;x<z&&ok;x++) {const a=order[x],b=p[a];if(f.c[n*i+a]!==g.c[n*j+b]){ok=false;break;}
        for(let y=0;y<x;y++){const t=order[y];if(f.w[index[1<<i|1<<a|1<<t]]!==g.w[index[1<<j|1<<b|1<<p[t]]]){ok=false;break;}}
      }
      if(!ok)continue;p[i]=j;used[j]=1;if(extend(z+1))return true;used[j]=0;p[i]=-1;
    }
    return false;
  }
  return extend(0);
}
function registry(k) {
  const groups=new Map(),features=[],words=[];
  return {words,insert(w) {
    const f=describe(k,w),l=groups.get(f.key)||[];
    for(const i of l)if(same(k,f,features[i]))return [false,i];
    const i=words.length,copy=w.slice();features.push({...f,w:copy});words.push(copy);l.push(i);groups.set(f.key,l);return [true,i];
  }};
}
function retune(k,inputs,layers) {
  const reg=registry(k),ops=[],stats=[],V=Array.from({length:k.n},(_,i)=>i);
  for(let z=0;z<layers.length;z++) {
    const raw=inputs[z],flags=layers[z].flags,st={flags:flags.length,orientations:0,new:0,old:0,duplicates:0,loss:{}},before=reg.words.length;
    for(const [id,a,b,o,c,l]of flags) {
      const old=V.filter(i=>i!==a&&i!==b),order=[a,b,...old.filter(i=>!(o>>i&1)),...old.filter(i=>o>>i&1)],B=new Uint8Array(k.triples.length);
      for(let j=0;j<B.length;j++){const[p,q,r]=k.points[j];if(p===0&&q===1)B[j]=Number(r<15);
        else{const src=k.index[1<<order[p]|1<<order[q]|1<<order[r]];B[j]=raw[102*id+(src>>3)]>>(src&7)&1;}}
      const D=[];for(let i=2;i<15;i++)for(let j=i+1;j<15;j++){const x=k.index[1|1<<i|1<<j],y=k.index[2|1<<i|1<<j];if(B[x]&&B[y])D.push([x,y]);}
      if(D.length!==l)throw Error('Duplicate-pair count');st.loss[l]=(st.loss[l]||0)+1;
      for(let s=0;s<1<<l;s++) {
        st.orientations++;const w=B.slice();for(let i=0;i<l;i++)w[D[i][s>>i&1]]=0;
        const [added,num]=reg.insert(w);if(added){st.new++;ops.push([z,id,a,b,o,s]);}else if(num<before)st.old++;else st.duplicates++;
      }
    }
    stats.push(st);
  }
  return {words:reg.words,stats,ops};
}
function neutral(k,seeds) {
  const reg=registry(k),stages=[],moves=[];for(const w of seeds)if(!reg.insert(w)[0])throw Error('duplicate seed');
  for(let lo=0,hi=reg.words.length;lo<hi;) {
    const st={size:hi,expanded:hi-lo,legal:0,existing:0,added:0};
    for(let i=lo;i<hi;i++) {const w=reg.words[i].slice();
      for(let a=0;a<w.length;a++)if(!w[a]) {
        let block=null,num=0;
        for(const t of k.other[a])if(w[t[0]]&&w[t[1]]&&w[t[2]]){block=t;if(++num>1)break;}
        if(!num)throw Error('Physical augmentation from '+i+' at '+a);
        if(num===1)for(const d of block)if(((k.triples[d]&3)===3)===((k.triples[a]&3)===3)) {
          st.legal++;w[d]=0;w[a]=1;if(reg.insert(w)[0]){st.added++;moves.push([i,d,a]);}else st.existing++;w[d]=1;w[a]=0;
        }
      }
    }
    stages.push(st);lo=hi;hi=reg.words.length;
  }
  return {words:reg.words,stages,moves};
}
function deletions(k,seeds,child) {
  const reg=registry(child),records=[],hits={};
  for(let i=0;i<seeds.length;i++)for(let v=2;v<18;v++){
    const mask=(1<<v)-1,w=Uint8Array.from(child.triples,t=>seeds[i][k.index[(t&mask)|((t&~mask)<<1)]]);
    const [newType]=reg.insert(w);if(!newType)continue;
    const e=w.reduce((a,b)=>a+b,0),c=w.reduce((s,b,j)=>s+((child.triples[j]&3)===3?b:0),0);
    records.push([i,v,e,c]);const key=c+'/'+e;hits[key]=(hits[key]||0)+1;
  }
  return {words:reg.words,records,hits};
}
function pack(words){const stride=Math.ceil(words[0].length/8),out=new Uint8Array(stride*words.length);for(let i=0;i<words.length;i++)for(let j=0;j<words[i].length;j++)if(words[i][j])out[i*stride+(j>>3)]|=1<<(j&7);return out;}

function parseBitsText(text,size){return text.trim().split(/\s+/).map(line=>{if(line.length!==size||/[^01]/.test(line))throw Error('Bad incidence word');return Uint8Array.from(line,c=>c==='1'?1:0);});}
function unbits(raw,size){const step=Math.ceil(size/8);if(raw.length%step)throw Error('Invalid word length');return Array.from({length:raw.length/step},(_,j)=>Uint8Array.from({length:size},(_,i)=>raw[j*step+(i>>3)]>>(i&7)&1));}
function concatenate(buffers){const ans=new Uint8Array(buffers.reduce((s,v)=>s+v.length,0));let n=0;for(const v of buffers){ans.set(v,n);n+=v.length;}return ans;}
function induced405(K,k,words){const rr=registry(k),ops=[],h={},labelled={};let outside=0;for(let row=0;row<words.length;row++){const w=words[row];for(let v=0;v<17;v++){const lower=(1<<v)-1;const W=Uint8Array.from(k.triples,t=>w[K.index[(t&lower)|((t&~lower)<<1)]]);const q=W.reduce((a,b)=>a+b,0);labelled[q]=(labelled[q]||0)+1;if(q<331||q>334){outside++;continue;}if(rr.insert(W)[0]){ops.push([q,row,v]);h[q]=(h[q]||0)+1;}}}return {ops,words:rr.words,h,labelled,outside};}
function run334(words,first,stop,F){const stats={bases:0,outsiders:0,coarse:0,coverNodes:0,coverLeaves:0,colCalls:0,colNodes:0,satCalls:0,satNodes:0,timedout:0,success:0},detail=[],pending=[];
for(let idx=first;idx<stop;idx++){const m=F.markModel(16,words[idx-first]);let subtotal=[0,0,0,0,0,0,0,0];for(let t=0;t<m.triples.length;t++){stats.outsiders++;const flag=F.fastFlag(m,m.triples[t],true);if(!flag)continue;subtotal[0]++;
 let tout=false,success=false;const result=F.checkCover(flag,{hered:true,level:2,limit:300000,terminal:(f,B)=>{subtotal[3]++;
 const c=F.colouredSpokes(f,B,true,150000,(g,r,h)=>{subtotal[5]++;const z=F.colourNN(g,r,h,150000);subtotal[6]+=z.nodes;return z;});subtotal[4]+=c.nodes;
 if(c.timeout){tout=true;return true;}if(c.accept){success=true;pending.push({idx,t,flag:flag.oo,col:c});return true;}return false;}});
 subtotal[1]+=result.nodes;subtotal[2]+=result.leaves;if(result.timeout||tout){subtotal[7]++;pending.push({idx,t,timeout:true});}if(success)stats.success++;
 }
 for(const [j,k]of['coarse','coverNodes','coverLeaves','colCalls','colNodes','satCalls','satNodes','timedout'].entries())stats[k]+=subtotal[j];
 stats.bases++;detail.push(subtotal);}return {first,stop,stats,detail,pending};}
function makeKernel(){function markModel(n,word){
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
function fastFlag(M,oo,hered){const {fac,degree,q}=M,V=M.V,mask=oo.reduce((s,j)=>s|1<<j,0),N=V.filter(v=>!(mask>>v&1)),cap=2*q-478-oo.reduce((s,i)=>s+degree[i],0),delta=N.map(i=>degree[i]-61);if(cap+(hered?1:0)<0||delta.some(x=>x<0))return null;const [u,v,w]=oo.map(x=>1<<x),nn=N.map(i=>{const p=1<<i;return N.map(j=>{const m=p|1<<j;return j===i?0:fac[m|u]|(fac[m|v]<<1)|(fac[m|w]<<2);});}),pp=[[0,1],[0,2],[1,2]],pair=[3,5,6],no=[u|v,u|w,v|w].map(p=>N.map(i=>fac[p|1<<i]));
return {q,N,oo,nn,no,pp,pair,ooo:fac[mask],cap,delta,mu:oo.map(v=>degree[v]),get inside(){const t=[];for(let i=0;i<13;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(fac[1<<N[i]|1<<N[j]|1<<N[k]])t.push([i,j,k]);return t;}};
};return {markModel,checkCover,colouredSpokes,colourNN,fastFlag}}


const root=__dirname,stats=JSON.parse(fs.readFileSync(path.join(root,'receipt.json'))),source=zlib.gunzipSync(cp.execFileSync('git',['cat-file','blob',stats.input],{maxBuffer:3000000})),words=unbits(source,680),a=lattice(17),b=lattice(16);b.unmarked=true;for(const w of words){assert.equal(w.reduce((s,v)=>s+v),405);assert.ok(!w.some((x,i)=>x&&a.other[i].some(f=>f.every(j=>w[j]))));}assert.equal(words.length,2028);const deck=induced405(a,b,words);assert.deepEqual(deck.labelled,stats.labelled);assert.deepEqual(deck.h,stats.ordinary);assert.deepEqual(deck.ops,JSON.parse(fs.readFileSync(path.join(root,'parents.json'))));assert.deepEqual(Buffer.from(pack(deck.words)),fs.readFileSync(path.join(root,'deck.bin')));const u=deck.words.map(w=>Array.from(w).join('')),r=run334(u,0,u.length,makeKernel());assert.deepEqual(r.pending,[]);assert.deepEqual(r.stats,stats.search);console.log(JSON.stringify(stats));
