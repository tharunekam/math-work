export function prepareNativeGeometry(data,unzip,hash) {
  const N=2187,F=3481,L=N*F,lab=Uint32Array.from({length:L},(_,i)=>i),ring=lab.slice(),flags=new Uint8Array(L);
  function varints(a){let p=0;return {more:()=>p<a.length,next(){let x=0,s=1;while(p<a.length){const v=a[p++];x+=(v&127)*s;if(v<128)return x;s*=128;}throw Error('unterminated ULEB');}};}
  for(const [i,item] of data.classes.shards.entries()){const b=unzip(data.shards[i],item.uncompressed_bytes);if(hash(b)!==item.uncompressed_sha256)throw Error('corrupt class shard');
    const r=varints(b);let h=0;while(r.more()){h+=r.next();let k=h;for(let n=r.next();n>0;n--){k+=r.next();lab[k]=h;ring[k]=ring[h];ring[h]=k;}}}
  if(hash(new Uint8Array(lab.buffer))!==data.classes.labels_u32le_sha256)throw Error('class map digest');
  for(const obj of data.physical){const a=unzip(obj.flags_zlib_base64,obj.planes*N);if(hash(a)!==obj.sha256)throw Error('physical shard');flags.set(a,obj.plane_start*N);}
  for(const p of data.overlay.new_exterior_indices)flags[p]=2;
  for(const [field,polarity] of [['new_interior',1],['new_exterior',2]]){const obj=data.delta[field],a=unzip(obj.zlib_base64,obj.uncompressed_bytes);if(hash(a)!==obj.raw_sha256)throw Error('conditional flags shard');
    const r=varints(a);let p=0;while(r.more()){p+=r.next();if(flags[p]&&flags[p]!==polarity)throw Error('opposing original flags');flags[p]=polarity;}}
  if(hash(flags)!==data.delta.complete_status_sha256)throw Error('physical digest');
  const plus=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N),small=new Uint8Array(81*81);
  function addition(a,b){let ans=0,w=1;while(a||b){ans+=w*((a%3+b%3)%3);a=Math.floor(a/3);b=Math.floor(b/3);w*=3;}return ans;}
  for(let a=0;a<81;a++)for(let b=0;b<81;b++)small[81*a+b]=addition(a,b);
  for(let a=0;a<N;a++)for(let b=0;b<N;b++)plus[N*a+b]=small[a%81*81+b%81]+81*small[(a/81|0)*81+(b/81|0)];
  for(let i=0;i<N;i++){opp[i]=plus[N*i+i];rep[i]=Math.min(i,opp[i]);}
  const buf=unzip(data.bank.grouped_zlib_base64,data.bank.grouped_bytes);if(hash(buf)!==data.bank.grouped_sha256)throw Error('native table digest');
  const view=new DataView(buf.buffer,buf.byteOffset,buf.byteLength),tables=new Map();let idx=0;
  const u8=()=>view.getUint8(idx++),u16=()=>{const k=view.getUint16(idx,true);idx+=2;return k},u32=()=>{const k=view.getUint32(idx,true);idx+=4;return k};
  for(let m=0;m<36;m++){if(u8()!==m)throw Error('native mark order');for(let ng=u16();ng>0;ng--){const axes=Array.from({length:13},u16),nr=u16();for(let j=0;j<nr;j++){
    const id=u16(),holes=Array.from({length:3},u8),colors=u32(),sums=[0,...holes.map(h=>h&16?opp[axes[h&15]]:axes[h&15])];tables.set(8192*m+id,axes.map((d,k)=>N*d+sums[colors>>(2*k)&3]));}}}
  if(idx!==buf.length)throw Error('native geometry trailing bytes');
  const allowed=data.domains.native_domains.find(x=>x.id_at_7===1352),roster=Uint8Array.fromBase64(allowed.raw_native_36x8192_LSB_base64);if(hash(roster)!==allowed.native_36x8192_sha256)throw Error('original domain digest');
  const D=new Int16Array(N).fill(-1);D[1]=D[2]=0;const xs=data.catalogue.rows.map(r=>r.reduce((a,d)=>3*a+d,0));
  for(const tri of data.catalogue.specification){const v=tri.map((x,i)=>3*xs[x]+(data.catalogue.phases[x]+Number(i===2))%3),s=addition(addition(v[0],v[1]),v[2]);for(const a of v)for(const b of v)if(a!==b)D[addition(a,opp[b])]=s;}
  for(const k of tables.get(7*8192+1352)){const a=k/N|0;D[a]=D[opp[a]]=k%N;}
  const positive=Array.from({length:F},()=>[]);for(let i=0;i<L;i++)if(flags[i]===1)positive[i/N|0].push(i%N);
  return {N,F,L,lab,ring,flags,plus,opp,rep,tables,roster,D,positive};
}

export function closeNativePrefix(g,prefix,budget=500000) {
  const {N,F,lab,ring,flags,plus,opp,tables}=g,D=g.D.slice(),extra=[],active=[];
  for(const [m,id] of prefix){const h=tables.get(8192*m+id);if(!h)throw Error('unknown native id');for(const k of h){const a=k/N|0,t=k%N;if(D[a]>=0&&D[a]!==t)throw Error('incompatible signed prefix');if(D[a]<0){extra.push(a,opp[a]);D[a]=D[opp[a]]=t;}}}
  for(let d=1;d<N;d++)if(D[d]>=0)active.push(d);
  const truth=flags.slice(),inside=g.positive.map(v=>v.slice()),work=[],cause=new Map();let ends=null,why='';
  function assign(x,y,z,t){if(truth[z]===t)return true;cause.set(2*lab[z]+t-1,[x,y,z]);let w=z;
    do{if(truth[w]!==t){if(truth[w]){ends=[2*w+t-1,2*w+truth[w]-1];why='opposite';return false;}
        truth[w]=t;work.push(2*w+t-1);if(t===1){const i=Math.floor(w/N);inside[i].push(w%N);if(inside[i].length===28){ends=inside[i].map(p=>2*(i*N+p));why='capacity';return false;}}}
      w=ring[w];}while(w!==z);return true;}
  function center(i,x,directions){const off=i*N;for(const d of directions){const y=plus[x*N+d],z=plus[D[d]*N+opp[plus[x*N+y]]];const a=truth[off+y],b=truth[off+z];
    if(a&&a!==b&&!assign(off+x,off+y,off+z,a))return false;if(b&&!a&&!assign(off+x,off+z,off+y,b))return false;}return true;}
  initial:for(let i=0;i<F;i++)for(const x of g.positive[i])if(!center(i,x,extra))break initial;
  for(let j=0;!ends&&j<work.length;j++){if(work.length>budget){why='bounded';break;}const k=work[j],p=Math.floor(k/2),i=p/N|0,y=p%N,off=i*N;if(!(k%2)){center(i,y,active);continue;}
    for(const x of inside[i]){const d=plus[x*N+opp[y]];if(D[d]<0)continue;const z=plus[D[d]*N+opp[plus[x*N+y]]];if(truth[off+z]!==2&&!assign(off+x,p,off+z,2))break;}}
  function explain(literals){const done=new Set(),steps=[];function walk(k){if(done.has(k))return;done.add(k);const p=k/2|0,t=1+k%2;if(flags[p]===t)return;const [x,y,z]=cause.get(2*lab[p]+t-1);walk(2*x);walk(2*y+t-1);steps.push([x,y,z,p,t]);}for(const k of literals)walk(k);return steps;}
  const terminal=ends?{terminal:why,literals:ends,steps:explain(ends)}:null;return {D,inside,truth,added:work.length,terminal,explain};
}
