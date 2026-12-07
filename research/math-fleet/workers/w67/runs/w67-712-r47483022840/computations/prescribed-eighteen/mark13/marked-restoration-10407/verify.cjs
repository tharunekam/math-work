'use strict';const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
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
// Compute forced pairs and minimum full degrees on the labelled old 17-set.
function requirements(k,w){
 const {n,triples,points,index,count,other}=k,all=(1<<n)-1,V=Array.from({length:n},(_,i)=>i),D=V.map(()=>0),mu=V.map(()=>new Uint8Array(n)),link=V.map(()=>new Uint32Array(n)),req=new Uint32Array(n),av=Uint32Array.from(V,i=>all^(1<<i));
 let e=0,c=0;for(let t=0;t<w.length;t++)if(w[t]){const[a,b,h]=points[t];e++;if(a===0&&b===1)c++;for(const x of[a,b,h])D[x]++;
 for(const[i,j,z]of[[a,b,h],[b,a,h],[a,h,b],[h,a,b],[b,h,a],[h,b,a]]){mu[i][j]++;link[i][j]|=1<<z;}}
 if(c!==12&&c!==13)throw Error('Unexpected degree');
 const type=V.map(i=>i<2?0:w[index[3|1<<i]]?1:2),min=type.map(t=>t===0?79:t===1?80:82),delta=484-e-(c===12?80:82);
 const base=V.map(i=>min[i]-D[i]),T=V.map(()=>new Int8Array(n)),T3=new Int8Array(w.length);
 const required=(i,j)=>{req[i]|=1<<j;req[j]|=1<<i;},forbid=(i,j)=>{av[i]&=~(1<<j);av[j]&=~(1<<i);};
 if(c===12)required(0,1);else forbid(0,1);
 for(let t=0;t<w.length;t++)if(!w[t]&&!other[t].some(f=>w[f[0]]&&w[f[1]]&&w[f[2]])){const[a,b,h]=points[t];required(a,b);required(a,h);required(b,h);}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let cap=335;if(i>=2&&j>=2){const nN=Number(type[i]===1)+Number(type[j]===1);cap=[329,332,334][nN];}T[i][j]=T[j][i]=484-cap-min[i]-min[j]+mu[i][j];}
 for(let z=0;z<w.length;z++){const[a,b,d]=points[z];if(w[z]){if((req[a]>>b&1)&&(req[a]>>d&1))forbid(b,d);if((req[b]>>a&1)&&(req[b]>>d&1))forbid(a,d);if((req[d]>>a&1)&&(req[d]>>b&1))forbid(a,b);}
 let cap=275;if(a>=2){const ns=(type[a]===1)+(type[b]===1)+(type[d]===1);cap=[265,269,275,275][ns];}
 T3[z]=484-cap-min[a]-min[b]-min[d]+mu[a][b]+mu[a][d]+mu[b][d]-w[z];}
 const floors=V.map(i=>Math.max(0,count[req[i]]-base[i])),ceilings=V.map(i=>count[av[i]]-base[i]),contradiction=delta<0||delta>3||V.some(i=>(req[i]&~av[i])||floors[i]>ceilings[i]);
 return {e,c,type,min,delta,base,T,T3,req,av,floors,ceilings,contradiction};
}
// Enumerate integral excess degrees. A profile fixes every new link row size.
// Pair and three-vertex deletion caps exclude or constrain individual graph edges.
function profileSieve(k,w,dat,solve=null) {
 const {n,triples,points,index,count}=k,V=Array.from({length:n},(_,i)=>i),{T,T3,req,av,base,floors,ceilings,delta}=dat,eps=floors.slice(),stats={profiles:0,pair:0,triangle:0,capacity:0,solves:0,truth:null,timeout:false};
 if(dat.contradiction)return stats;
 function test(){stats.profiles++;const ok=av.slice(),must=req.slice();
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){const spare=eps[i]+eps[j]-T[i][j];if(spare<0||(spare===0&&(must[i]>>j&1)))return false;if(spare===0){ok[i]&=~(1<<j);ok[j]&=~(1<<i);}}
  stats.pair++;const triBound=new Uint8Array(triples.length);
  for(let f=0;f<triples.length;f++){const[a,b,h]=points[f],s=Math.min(w[f]?2:3,eps[a]+eps[b]+eps[h]-T3[f]);const br=(must[a]>>b&1)+(must[a]>>h&1)+(must[b]>>h&1);
   if(br>s)return false;triBound[f]=s;if(s===br&&s<3){if(!(must[a]>>b&1)){ok[a]&=~(1<<b);ok[b]&=~(1<<a);}if(!(must[a]>>h&1)){ok[a]&=~(1<<h);ok[h]&=~(1<<a);}if(!(must[b]>>h&1)){ok[b]&=~(1<<h);ok[h]&=~(1<<b);}}
  }
  stats.triangle++;const goal=V.map(i=>base[i]+eps[i]);if(V.some(i=>count[ok[i]]<goal[i]))return false;stats.capacity++;if(solve){stats.solves++;const r=solve(k,goal,ok,must,triBound);stats.traversed=(stats.traversed||0)+r.nodes;if(r.truth){stats.truth={eps:eps.slice(),rows:r.truth};return true;}if(r.timeout){stats.timeout=true;return true;}}return false;}
  function split(i,left){if(i===n)return left===0&&test();const lo=floors[i],hi=Math.min(ceilings[i],lo+left);for(let d=lo;d<=hi;d++){eps[i]=d;if(split(i+1,left-(d-lo)))return true;}return false;}
  const mn=V.slice(2).reduce((s,i)=>s+floors[i],0);for(let S=delta+mn;S<=3;S++)for(let a=floors[0];a<=Math.min(8-S-floors[1],ceilings[0]);a++){const b=8-S-a;if(b>ceilings[1])continue;eps[0]=a;eps[1]=b;if(split(2,S-delta-mn))return stats;}return stats;
}
// Fix one undecided vertex row at a time. The remaining row totals and
// permitted pairs are updated for all triangles touching the chosen vertex.
function exactDegree(k,goal,av,req,triBound,limit=500000){const {n,points,count}=k,V=Array.from({length:n},(_,i)=>i),all=(1<<n)-1,twos=V.map(()=>new Uint32Array(n)),ones=V.map(()=>new Uint32Array(n)),res={nodes:0,truth:null,timeout:false};for(let t=0;t<points.length;t++)if(triBound[t]<3){const[a,b,h]=points[t];for(const[i,j,x]of[[a,b,h],[b,a,h],[a,h,b],[h,a,b],[b,h,a],[h,b,a]]){twos[i][j]|=1<<x;if(triBound[t]<=1)ones[i][j]|=1<<x;}}
 const Q=new Uint32Array(n);function dfs(left,avail,g,rq){if(++res.nodes>limit){res.timeout=true;return true;}if(!left){res.truth=Array.from(Q);return true;}let best=-1,cost=1e30;for(let z=left;z;z&=z-1){const x=31-Math.clz32(z&-z),must=rq[x]&left,may=avail[x]&left,d=count[may],m=count[must],want=g[x];if(want<m||want>d||(must&~may))return false;const t=Math.min(want-m,d-want);let combinations=1;for(let i=1;i<=t;i++)combinations=combinations*(d-m-i+1)/i;if(combinations<cost){best=x;cost=combinations;}}
 const x=best,bit=1<<x,next=left^bit,must=rq[x]&next,free=avail[x]&next&~must,want=g[x];for(let sub=free;;sub=(sub-1)&free){const picked=must|sub;if(count[picked]===want){const a=avail.slice(),h=g.slice();let good=true;for(let b=picked;b;b&=b-1){const j=31-Math.clz32(b&-b);if(ones[x][j]&picked){good=false;break;}const ban=(twos[x][j]&picked)|(ones[x][j]&next);if(ban&rq[j]){good=false;break;}a[j]&=~ban;for(let e=ban;e;e&=e-1)a[31-Math.clz32(e&-e)]&=~(1<<j);h[j]--;}if(good){const pre=Q[x];Q[x]|=picked;for(let b=picked;b;b&=b-1)Q[31-Math.clz32(b&-b)]|=bit;if(dfs(next,a,h,rq))return true;for(let b=picked;b;b&=b-1)Q[31-Math.clz32(b&-b)]^=bit;Q[x]=pre;}}if(!sub)break;}return false;}
 dfs(all,av,goal,req);return res;
}
function starFilter(k,w,dat,allowed) {
 const {n,index}=k,old=Array.from({length:n-2},(_,i)=>i+2),D=Array.from({length:16},()=>new Uint8Array(16));
 for(let i=0;i<15;i++)for(let j=i+1;j<15;j++){const a=old[i],b=old[j];D[i][j]=D[j][i]=Number(Boolean(w[index[1|1<<a|1<<b]]&&w[index[2|1<<a|1<<b]]));}
 for(let i=0;i<15;i++){const a=old[i],can=Boolean((allowed[0]>>a&1)&&(allowed[1]>>a&1));if(can&&(dat.c===13||dat.type[a]===2))D[i][15]=D[15][i]=1;}
 const deg=D.map(row=>row.reduce((s,v)=>s+v,0)),total=deg.reduce((s,v)=>s+v,0)/2;if(total<16)return false;
 for(let i=0;i<16;i++){if(total-deg[i]<10)return false;for(let j=i+1;j<16;j++)if(total-deg[i]-deg[j]+D[i][j]<4)return false;}return true;
}
function restoreCertificate(K,k,w,rows){const x=new Uint8Array(K.triples.length);for(let i=0;i<x.length;i++){const[a,b,c]=K.points[i];x[i]=c===17?(rows[a]>>b)&1:w[k.index[1<<a|1<<b|1<<c]];}const e=x.reduce((s,y)=>s+y,0),c=x.reduce((s,y,i)=>s+((K.triples[i]&3)===3?y:0),0);if(e!==484||c!==13||x.some((y,i)=>y&&K.other[i].some(f=>f.every(j=>x[j]))))throw Error('Invalid full witness');return x;}
function scanSeventeen(words,first,last,exact=true,limit=500000){const k=lattice(17),K=lattice(18),receipts=[],sums={parents:0,oldReject:0,starReject:0,profiles:0,pair:0,triangle:0,capacity:0,solves:0,nodes:0,timeout:0};for(let i=first;i<last;i++){const w=words[i],dat=requirements(k,w);let r=null,tag='test';if(dat.contradiction){tag='initial';sums.oldReject++;}else if(!starFilter(k,w,dat,dat.av)){tag='star';sums.starReject++;}else{r=profileSieve(k,w,dat,exact?(...a)=>exactDegree(...a,limit):null);for(const key of ['profiles','pair','triangle','capacity','solves'])sums[key]+=r[key];sums.nodes+=r.traversed||0;if(r.timeout)sums.timeout++;}sums.parents++;receipts.push([i,dat.e,dat.c,tag,r?.profiles||0,r?.pair||0,r?.triangle||0,r?.capacity||0,r?.traversed||0,!!r?.timeout]);if(r?.truth)return {sums,receipts,witness:Array.from(restoreCertificate(K,k,w,r.truth.rows)),at:i,eps:r.truth.eps};}return {sums,receipts};}
function runPositiveControls(K,k,words18,records,repetitions=20){let passed=0,nodes=0;for(let i=0;i<records.length&&passed<repetitions;i+=Math.max(1,Math.floor(records.length/repetitions))){
 const [id,x]=records[i],W=words18[id],low=(1<<x)-1,map=t=>(t&low)|((t&~low)<<1),w=Uint8Array.from(k.triples,t=>W[K.index[map(t)]]),dat=requirements(k,w),g=Array(17).fill(0);
 for(let a=0;a<17;a++)for(let b=a+1;b<17;b++){const q=W[K.index[map(1<<a|1<<b)|(1<<x)]];if(q){g[a]++;g[b]++;}}
 const cap=Uint8Array.from(k.points,([a,b,c],z)=>w[z]?2:3);const r=exactDegree(k,g,dat.av,dat.req,cap,5000000);if(r.timeout||!r.truth)throw Error('Known 483-edge extension not reconstructed');for(let j=0;j<17;j++){if(k.count[r.truth[j]]!==g[j])throw Error('Control degree failure');}passed++;nodes+=r.nodes;}return {passed,nodes};}
function checkSmall(lattice,exactDegree){let v=1234567;const next=()=>{v=(Math.imul(v,1664525)+1013904223)>>>0;return v;},counts={cases:0,positive:0,negative:0,nodes:0};for(let rep=0;rep<120;rep++){const n=4+rep%3,k=lattice(n),V=Array.from({length:n},(_,i)=>i),pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);const mask=(1<<pairs.length)-1,orig=next()&mask,pc=k.count,req=new Uint32Array(n),av=new Uint32Array(n),base=new Uint32Array(n),tcap=new Uint8Array(k.triples.length);for(let i=0;i<pairs.length;i++){const[a,b]=pairs[i],on=orig>>i&1;if(on){base[a]|=1<<b;base[b]|=1<<a;}if(on||next()%3){av[a]|=1<<b;av[b]|=1<<a;}if(on&&next()%3===0){req[a]|=1<<b;req[b]|=1<<a;}}const deg=V.map(i=>pc[base[i]]);if(rep%2)deg[next()%n]=(deg[next()%n]+1)%n;for(let i=0;i<tcap.length;i++){const[a,b,c]=k.points[i],cur=(base[a]>>b&1)+(base[a]>>c&1)+(base[b]>>c&1);tcap[i]=rep%4===2?next()%4:Math.min(3,cur+(next()%2));if(!tcap[i])for(const[x,y]of[[a,b],[a,c],[b,c]]){av[x]&=~(1<<y);av[y]&=~(1<<x);}}
const r=exactDegree(k,deg,av,req,tcap,1000000);if(r.timeout)throw Error('Small test exhausted budget.');let expected=false;for(let m=0;m<=mask&&!expected;m++){const x=new Uint32Array(n);for(let j=0;j<pairs.length;j++)if(m>>j&1){const[a,b]=pairs[j];x[a]|=1<<b;x[b]|=1<<a;}if(V.some(i=>pc[x[i]]!==deg[i]||(x[i]&~av[i])||(req[i]&~x[i])))continue;if(k.points.some(([a,b,c],j)=>(x[a]>>b&1)+(x[a]>>c&1)+(x[b]>>c&1)>tcap[j]))continue;expected=true;}if(expected!==Boolean(r.truth))throw Error('Small exhaustive test '+rep+' expected '+expected+' got '+Boolean(r.truth));counts.cases++;counts[expected?'positive':'negative']++;counts.nodes+=r.nodes;}return counts;}
const data=JSON.parse(fs.readFileSync(path.join(__dirname,'receipt.json'))),input=process.argv[2];if(!input)throw Error('Pass the directory of physical marked corpus tree 15bd6b60d1905adb3ec3905edc4f5ea33e3adece.');const words=unbits(fs.readFileSync(path.join(input,'marked-17.bin')),680),r=scanSeventeen(words,0,words.length,true,500000);assert.deepEqual(r.sums,data.counts);assert.ok(!r.witness);assert.equal(r.receipts.map(a=>a.join('\t')).join('\n')+'\n',fs.readFileSync(path.join(__dirname,'parents.tsv'),'utf8'));const guarded=checkSmall(lattice,exactDegree);assert.deepEqual(guarded,data.toy);const parentWords=unbits(Buffer.concat(['initial-483.bin','extra-483.bin'].map(p=>fs.readFileSync(path.join(input,p)))),816),op=JSON.parse(fs.readFileSync(path.join(input,'marked-17-deletions.json')));const c=runPositiveControls(lattice(18),lattice(17),parentWords,op,8);assert.deepEqual(c,data.positive);console.log(JSON.stringify(data));
