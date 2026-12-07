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
function complementDegrees(k,target,available,required,triangleCap,limit=1000000) {
  const n=k.n,all=(1<<n)-1,vertices=Array.from({length:n},(_,i)=>i),rows=new Uint32Array(n);
  const allowed=Uint32Array.from(vertices,i=>all&~((1<<i)|required[i])),forced=Uint32Array.from(vertices,i=>all&~((1<<i)|available[i])),degree=target.map(v=>n-1-v);
  const minimum=new Uint8Array(n*n*n);for(let t=0;t<k.triples.length;t++){const [i,j,h]=k.points[t],r=3-triangleCap[t];for(const [a,b,c]of[[i,j,h],[i,h,j],[j,i,h],[j,h,i],[h,j,i],[h,i,j]])minimum[(n*a+b)*n+c]=r;}
  let nodes=0,timed=false,truth=null;
  function visit(left,req,deg){if(++nodes>limit){timed=true;return true;}if(!left){truth=Array.from(rows,(r,i)=>all&~(r|1<<i));return true;}
    let pivot=-1,best=1e30;
    for(let i=n-1;i>=0;i--)if(left>>i&1){const need=req[i]&left,ok=allowed[i]&left,m=k.count[need],d=k.count[ok];if((need&~ok)||deg[i]<m||deg[i]>d)return false;
      const s=Math.min(deg[i]-m,d-deg[i]);let cost=1;for(let x=0;x<s;x++)cost=cost*(d-m-x)/(x+1);if(cost<best){best=cost;pivot=i;}}
    const bit=1<<pivot,rest=left^bit,must=req[pivot]&rest,free=(allowed[pivot]&rest)^must,want=deg[pivot],others=vertices.filter(i=>rest>>i&1);
    for(let sub=free;;sub=(sub-1)&free){const chosen=must|sub;if(k.count[chosen]===want){const nr=req.slice(),nd=deg.slice();let ok=true;
      for(let a=0;a<others.length&&ok;a++){const i=others[a],si=chosen>>i&1;nd[i]-=si;
        for(let b=0;b<a;b++){const j=others[b],missing=minimum[(n*pivot+i)*n+j]-si-(chosen>>j&1);
          if(missing>1||(missing===1&&!(allowed[i]>>j&1))){ok=false;break;}
          if(missing===1){nr[i]|=1<<j;nr[j]|=1<<i;}}}
      if(ok){const pre=rows[pivot];rows[pivot]|=chosen;for(const i of others)if(chosen>>i&1)rows[i]|=bit;if(visit(rest,nr,nd))return true;for(const i of others)if(chosen>>i&1)rows[i]^=bit;rows[pivot]=pre;}}
      if(!sub)break;}return false;
  }
  visit(all,forced,degree);return {nodes,truth,timeout:timed};
}
function alternateOne(k,w) {
 const n=k.n,V=Array.from({length:n},(_,i)=>i),all=(1<<n)-1,index=k.index;
 const deg=Array(n).fill(0),co=V.map(()=>new Int16Array(n)),forced=new Uint32Array(n),available=Uint32Array.from(V,i=>all^(1<<i));
 let e=0;for(let t=0;t<w.length;t++)if(w[t]){e++;const [a,b,c]=k.points[t];for(const i of[a,b,c])deg[i]++;for(const[i,j]of[[a,b],[a,c],[b,c]]){co[i][j]++;co[j][i]++;}}
 const oldCommon=V.map(i=>i>=2&&!!w[index[3|1<<i]]),c=oldCommon.filter(Boolean).length,newDegree=484-e,exNew=newDegree-(c===12?80:82),min=V.map(i=>i<2?79:oldCommon[i]?80:82);
 function force(i,j){forced[i]|=1<<j;forced[j]|=1<<i;}function ban(i,j){available[i]&=~(1<<j);available[j]&=~(1<<i);}
 if(c===12)force(0,1);else if(c===13)ban(0,1);else throw Error('bad old codegree');
 for(let j=0;j<w.length;j++)if(!w[j]){const [a,b,h]=k.points[j];let oldBlocked=false;
  for(let x=0;x<n&&!oldBlocked;x++)if(x!==a&&x!==b&&x!==h)oldBlocked=!!(w[index[1<<a|1<<b|1<<x]]&&w[index[1<<a|1<<h|1<<x]]&&w[index[1<<b|1<<h|1<<x]]);
  if(!oldBlocked){force(a,b);force(a,h);force(b,h);}}
 for(let t=0;t<w.length;t++)if(w[t]){const [a,b,h]=k.points[t];for(const [i,j,x]of[[a,b,h],[b,h,a],[h,a,b]])if((forced[i]>>j&1)&&(forced[i]>>x&1))ban(j,x);}
 const pair=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){const cap=i<2||j<2?335:[329,332,334][Number(oldCommon[i])+Number(oldCommon[j])],edges=e-deg[i]-deg[j]+co[i][j];pair.push([i,j,cap-edges-newDegree]);}
 const tri=k.points.map(([i,j,h],t)=>{const s=Number(oldCommon[i])+Number(oldCommon[j])+Number(oldCommon[h]),cap=i<2?275:[265,269,275,275][s],old=e-deg[i]-deg[j]-deg[h]+co[i][j]+co[i][h]+co[j][h]-w[t];return cap-old-newDegree;});
 const ex=Array(n).fill(0),record={profiles:0,pass:0,terminal:0,nodes:0,time:0,positive:null};if(exNew<0||exNew>3||V.some(i=>forced[i]&~available[i]))return record;
 function test(){const g=V.map(i=>min[i]+ex[i]-deg[i]);if(V.some(i=>g[i]<k.count[forced[i]]||g[i]>k.count[available[i]]))return false;record.profiles++;
 const ok=available.slice();for(const[i,j,c0]of pair){const cap=c0+g[i]+g[j];if(cap<(forced[i]>>j&1))return false;if(cap===0){ok[i]&=~(1<<j);ok[j]&=~(1<<i);}}record.pass++;
 const limit=new Uint8Array(w.length);for(let t=0;t<w.length;t++){const [i,j,h]=k.points[t],b=Math.min(w[t]?2:3,tri[t]+g[i]+g[j]+g[h]),required=(forced[i]>>j&1)+(forced[i]>>h&1)+(forced[j]>>h&1);if(required>b)return false;limit[t]=b;if(b===required){for(const[a,z]of[[i,j],[i,h],[j,h]])if(!(forced[a]>>z&1)){ok[a]&=~(1<<z);ok[z]&=~(1<<a);}}}
 if(V.some(i=>g[i]>k.count[ok[i]]))return false;record.terminal++;const z=complementDegrees(k,g,ok,forced,limit);record.nodes+=z.nodes;if(z.truth){record.positive=z.truth;return true;}if(z.timeout){record.time++;return true;}return false;}
 function assign(unit,lo){if(!unit)return test();for(let i=lo;i<n;i++){ex[i]++;if(assign(unit-1,i))return true;ex[i]--;}return false;}
 for(let S=exNew;S<=3;S++)for(let a=0;a<=8-S;a++){ex[0]=a;ex[1]=8-S-a;if(assign(S-exNew,2))return record;}return record;
}
function alternatePart(words,lo,hi){const k=lattice(17),rows=[],tot={profiles:0,pass:0,terminal:0,nodes:0,time:0};for(let i=lo;i<hi;i++){const r=alternateOne(k,words[i]);for(const key of Object.keys(tot))tot[key]+=r[key];rows.push([i,r.profiles,r.pass,r.terminal,r.nodes,r.time]);if(r.positive)return {positive:[i,r.positive],rows,tot};}return {rows,tot};}
function checkSmall(lattice,exactDegree){let v=1234567;const next=()=>{v=(Math.imul(v,1664525)+1013904223)>>>0;return v;},counts={cases:0,positive:0,negative:0,nodes:0};for(let rep=0;rep<120;rep++){const n=4+rep%3,k=lattice(n),V=Array.from({length:n},(_,i)=>i),pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);const mask=(1<<pairs.length)-1,orig=next()&mask,pc=k.count,req=new Uint32Array(n),av=new Uint32Array(n),base=new Uint32Array(n),tcap=new Uint8Array(k.triples.length);for(let i=0;i<pairs.length;i++){const[a,b]=pairs[i],on=orig>>i&1;if(on){base[a]|=1<<b;base[b]|=1<<a;}if(on||next()%3){av[a]|=1<<b;av[b]|=1<<a;}if(on&&next()%3===0){req[a]|=1<<b;req[b]|=1<<a;}}const deg=V.map(i=>pc[base[i]]);if(rep%2)deg[next()%n]=(deg[next()%n]+1)%n;for(let i=0;i<tcap.length;i++){const[a,b,c]=k.points[i],cur=(base[a]>>b&1)+(base[a]>>c&1)+(base[b]>>c&1);tcap[i]=rep%4===2?next()%4:Math.min(3,cur+(next()%2));if(!tcap[i])for(const[x,y]of[[a,b],[a,c],[b,c]]){av[x]&=~(1<<y);av[y]&=~(1<<x);}}
const r=exactDegree(k,deg,av,req,tcap,1000000);if(r.timeout)throw Error('Small test exhausted budget.');let expected=false;for(let m=0;m<=mask&&!expected;m++){const x=new Uint32Array(n);for(let j=0;j<pairs.length;j++)if(m>>j&1){const[a,b]=pairs[j];x[a]|=1<<b;x[b]|=1<<a;}if(V.some(i=>pc[x[i]]!==deg[i]||(x[i]&~av[i])||(req[i]&~x[i])))continue;if(k.points.some(([a,b,c],j)=>(x[a]>>b&1)+(x[a]>>c&1)+(x[b]>>c&1)>tcap[j]))continue;expected=true;}if(expected!==Boolean(r.truth))throw Error('Small exhaustive test '+rep+' expected '+expected+' got '+Boolean(r.truth));counts.cases++;counts[expected?'positive':'negative']++;counts.nodes+=r.nodes;}return counts;}
const dir=__dirname,marked=process.argv[2],primary=process.argv[3];if(!marked||!primary)throw Error('Pass the physical-corpus and primary proof directories.');const data=JSON.parse(fs.readFileSync(path.join(dir,'receipt.json'))),words=unbits(fs.readFileSync(path.join(marked,'marked-17.bin')),680),r=alternatePart(words,0,words.length);assert.deepEqual(r.tot,data.counts);assert.ok(!r.positive);const rows=fs.readFileSync(path.join(primary,'parents.tsv'),'utf8').trim().split('\n').map(x=>x.split('\t'));for(let i=0;i<rows.length;i++){const a=rows[i],b=r.rows[i];assert.deepEqual([+a[0],+a[4],+a[5],+a[7]],[b[0],b[1],b[2],b[3]]);assert.equal(b[5],0);}assert.equal(r.rows.map(r=>r.join('\t')).join('\n')+'\n',fs.readFileSync(path.join(dir,'parents.tsv'),'utf8'));assert.deepEqual(checkSmall(lattice,complementDegrees),data.toy);console.log(JSON.stringify(data));