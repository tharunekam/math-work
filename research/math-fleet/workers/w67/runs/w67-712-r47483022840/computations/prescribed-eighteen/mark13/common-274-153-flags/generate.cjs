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

function pairs274(word,a,b){
const K=lattice(16),k=lattice(15),old=Array.from({length:15},(_,i)=>i).filter(i=>i!==a&&i!==b),N=old.filter(i=>word[k.index[1<<a|1<<b|1<<i]]),O=old.filter(i=>!N.includes(i)),V=N.concat(O),order=[a,b,...N,15,...O],inv=new Int8Array(15);if(N.length!==10)throw Error('old mark');V.forEach((v,i)=>inv[v]=i);
const pc=K.count,ps=[],idx=Array.from({length:13},()=>new Int8Array(13)),T=[],la=[],lb=[],D=new Uint8Array(15);for(let t=0;t<455;t++)if(word[t])for(const i of k.points[t])D[i]++;
for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const e=ps.length;idx[i][j]=idx[j][i]=e;ps.push([i,j]);la[e]=word[k.index[1<<a|1<<V[i]|1<<V[j]]];lb[e]=word[k.index[1<<b|1<<V[i]|1<<V[j]]];}for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let h=j+1;h<13;h++)if(word[k.index[1<<V[i]|1<<V[j]|1<<V[h]]])T.push([idx[i][j],idx[i][h],idx[j][h]]);
function starMask(star){const o=new Uint32Array(3*8192);for(let m=1;m<8192;m++){const q=m&-m,i=31-Math.clz32(q),z=m-q;for(let x=0;x<3;x++)o[3*m+x]=o[3*z+x];for(let t=z;t;t&=t-1){const j=31-Math.clz32(t&-t),e=idx[i][j];if(star[e])o[3*m+(e>>5)]|=1<<(e&31);}}return o;}
const A0=starMask(la),B0=starMask(lb),reg=registry(K),ops=[],st={pairs:0,dense:0,packed:0,nodes:0,leaves:0},min=T.length-161;
for(let ac=0;ac<1024;ac++)for(let ao=0;ao<8;ao++){const A=ac|ao<<10,da=pc[A],room=1023^ac;if(da>10||D[a]+1+da<60)continue;for(let bc=room;;bc=bc-1&room){if(da+pc[bc]+3>=min)for(let bo=0;bo<8;bo++){
const B=bc|bo<<10,db=pc[B],sum=da+db;if(sum<min||db>10||D[b]+1+db<60)continue;st.pairs++;const x=A0[3*A]|B0[3*B],y=A0[3*A+1]|B0[3*B+1],z=A0[3*A+2]|B0[3*B+2],forbidden=pc[x&65535]+pc[x>>>16]+pc[y&65535]+pc[y>>>16]+pc[z&65535],budget=19+sum-forbidden;if(budget<0)continue;st.dense++;
const omit=[x,y,z],bit=(arr,e)=>arr[e>>5]>>>(e&31)&1,used=new Uint32Array(3),need=[];let packed=0;for(const f of T){const[e,g,h]=f;if(bit(omit,e)||bit(omit,g)||bit(omit,h))continue;need.push(f);if(!bit(used,e)&&!bit(used,g)&&!bit(used,h)){if(++packed>budget)break;for(const q of f)used[q>>5]|=1<<(q&31);}}if(packed>budget)continue;st.packed++;
const fix=new Uint8Array(78),cut=new Uint8Array(78),deg=Int8Array.from(V,(_,i)=>(A>>i&1)+(B>>i&1)),lower=Int8Array.from(V,(i,h)=>(h<10?60:62)-D[i]);for(let i=0;i<78;i++)if(!bit(omit,i)){const[u,v]=ps[i];deg[u]++;deg[v]++;}if(deg.some((d,i)=>d<lower[i]))continue;
function search(F,left){st.nodes++;if(!F.length){if(left!==0)throw Error('larger marked graph');if(deg.some(d=>d>11))return;st.leaves++;function edge(u,v){if(u===a&&v===b||u===b&&v===a)return 1;if(u===a||v===a)return A>>inv[u===a?v:u]&1;if(u===b||v===b)return B>>inv[u===b?v:u]&1;const t=idx[inv[u]][inv[v]];return +(!bit(omit,t)&&!cut[t]);}
const w=Uint8Array.from(K.points,ts=>{const h=ts.map(i=>order[i]);if(h.includes(15))return edge(...h.filter(i=>i!==15));return word[k.index[1<<h[0]|1<<h[1]|1<<h[2]]];});if(w.reduce((s,x)=>s+x,0)!==334||w.some((v,t)=>v&&K.other[t].some(f=>f.every(j=>w[j]))))throw Error('bad four-set');if(reg.insert(w)[0])ops.push([A,B,Array.from(cut.keys()).filter(e=>cut[e])]);return;}
if(!left)return;let mn=0,mx=0;for(let i=0;i<13;i++){mn+=Math.max(0,deg[i]-11);mx+=deg[i]-lower[i];}if(mn>2*left||mx<2*left)return;const seen=new Uint8Array(78);let guess=0,pivot,best=4;for(const f of F){let n=0,hit=false;for(const e of f){const[u,v]=ps[e];if(!fix[e]&&deg[u]>lower[u]&&deg[v]>lower[v]){n++;if(seen[e])hit=true;}}if(n===0)return;if(n<best){best=n;pivot=f;}if(!hit){if(++guess>left)return;for(const e of f){const[u,v]=ps[e];if(!fix[e]&&deg[u]>lower[u]&&deg[v]>lower[v])seen[e]=1;}}}
const ways=pivot.filter(e=>{const[u,v]=ps[e];return !fix[e]&&deg[u]>lower[u]&&deg[v]>lower[v];});for(const e of ways){const[u,v]=ps[e];cut[e]=1;deg[u]--;deg[v]--;search(F.filter(f=>!f.includes(e)),left-1);deg[u]++;deg[v]++;cut[e]=0;fix[e]=1;}for(const e of ways)fix[e]=0;}search(need,budget);}if(!bc)break;}}return {words:reg.words,ops,st};}
module.exports={pairs274,parseBitsText,pack,lattice,registry};
