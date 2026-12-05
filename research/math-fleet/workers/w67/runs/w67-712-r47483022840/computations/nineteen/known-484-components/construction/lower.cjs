'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),{createHash}=require('node:crypto');
function satSwitch(raw,indices,previousMinima){
 const n=18,T=[],idx=new Uint16Array(n*n*n);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const h=T.length;T.push([i,j,k]);for(const [a,b,c] of [[i,j,k],[j,i,k],[i,k,j],[k,i,j],[j,k,i],[k,j,i]])idx[(a*n+b)*n+c]=h;}
 const get=(i,j,k)=>idx[(i*n+j)*n+k],first=b=>31-Math.clz32(b&-b);let eligible=0,labels=0,augmentable=0,vis=0,possible=0;let examples=[],surv=[];
 for(const row of indices){if(row<0||102*(row+1)>raw.length)throw Error("row");const b=new Uint8Array(816),links=new Uint32Array(n*n),deg=new Uint16Array(n);
  function toggle(j){let [a,c,d]=T[j];links[a*n+c]^=1<<d;links[c*n+a]^=1<<d;links[a*n+d]^=1<<c;links[d*n+a]^=1<<c;links[c*n+d]^=1<<a;links[d*n+c]^=1<<a;}
  function blockers(j){const [a,c,d]=T[j];return links[a*n+c]&links[c*n+d]&links[a*n+d];}
  for(let k=0;k<816;k++)if((raw[row*102+(k>>3)]>>(k&7))&1){b[k]=1;toggle(k);for(const x of T[k])deg[x]++;}
  const minima=Array.from(deg).filter(x=>x===79).length;if(minima!==previousMinima)continue;eligible++;
  for(let q=0;q<816;q++)if(!b[q]){const B=blockers(q);if(!B)throw Error('input not saturated');
   if(B&(B-1))continue;const v=first(B);if(deg[v]<=80)continue;
   for(let m=0;m<3;m++){
    const h=T[q][m];if(deg[h]!==79)continue;possible++;
    const p=get(v,T[q][(m+1)%3],T[q][(m+2)%3]);if(!b[p])throw Error("not blocked");
    toggle(p);toggle(q);b[p]=0;b[q]=1;let sat=true;
    for(let k=0;k<816;k++)if(!b[k]&&!blockers(k)){sat=false;break;}
    if(sat){labels++;surv.push([row,p,q]);if(examples.length<3)examples.push([row,p,q,v,h]);}else augmentable++;
    toggle(p);toggle(q);b[p]=1;b[q]=0;
   }
  }vis++;
 }
 return {source_count:indices.length,sources_with_required_minimum_count:eligible,distinct_labelled_switches_tested:possible,saturated_target_witnesses:labels,extendible_target_witnesses:augmentable,examples,surv};
}
function classifyNeighborMasks(raw,edits,expectedMinima){
 const n=18,rows=[],ids=new Uint16Array(n*n*n),V=[...Array(n).keys()];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){let i=rows.length;rows.push([a,b,c]);for(const [u,v,w] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])ids[(u*n+v)*n+w]=i;}
 const idx=(a,b,c)=>ids[(a*n+b)*n+c],pack=v=>String.fromCharCode(...v),pc=z=>{z-=z>>>1&0x55555555;z=(z&0x33333333)+(z>>>2&0x33333333);return ((z+(z>>>4)&0xf0f0f0f)*0x1010101)>>>24;},bit=z=>31-Math.clz32(z&-z);
 const cells=new Map(),reps=[],maps=[],times={comparisons:0,backtracks:0};
 function newGraph(source,deleted,added){
  const base=raw.slice(102*source,102*(source+1));if(!(base[deleted>>3]>>(deleted&7)&1)||(base[added>>3]>>(added&7)&1))throw Error('switch identity');
  base[deleted>>3]^=1<<(deleted&7);base[added>>3]^=1<<(added&7);
  const neigh=new Uint32Array(n*n),deg=new Uint8Array(n),E=[];
  for(let i=0;i<rows.length;i++)if(base[i>>3]>>(i&7)&1){let [a,b,c]=rows[i];E.push(rows[i]);deg[a]++;deg[b]++;deg[c]++;neigh[a*n+b]|=1<<c;neigh[b*n+a]|=1<<c;neigh[a*n+c]|=1<<b;neigh[c*n+a]|=1<<b;neigh[b*n+c]|=1<<a;neigh[c*n+b]|=1<<a;}
  if(E.length!==484||Array.from(deg).filter(d=>d===79).length!==expectedMinima)throw Error('target size');
  let cc=Array.from(deg);const cmap=s=>{const lk=[...new Set(s)].sort();return [s.map(c=>lk.indexOf(c)),lk.length]};let [initial,k]=cmap(cc);cc=initial;
  for(;;){
   const z=V.map(u=>pack([cc[u],...V.filter(v=>v!==u).map(v=>cc[v]*20+pc(neigh[u*n+v])).sort((a,b)=>a-b)]));
   const [ny,h]=cmap(z);cc=ny;if(h>k&&h<n){k=h;continue;}k=h;if(k===n)break;
   const sig=V.map(()=>new Uint8Array(k*k));for(const [a,b,c] of E){const v=cc[a],w=cc[b],x=cc[c];sig[a][Math.min(w,x)*k+Math.max(w,x)]++;sig[b][Math.min(v,x)*k+Math.max(v,x)]++;sig[c][Math.min(v,w)*k+Math.max(v,w)]++;}
   const [nc,k2]=cmap(sig.map((s,u)=>String.fromCharCode(cc[u])+pack(s)));cc=nc;if(k2===k||k2===n){k=k2;break;}k=k2;
  }
  const pal=E.map(t=>{const [a,b,c]=t.map(i=>cc[i]).sort((u,v)=>u-v);return (a*18+b)*18+c;}).sort((u,v)=>u-v);
  const hist=V.map(v=>cc[v]*160+deg[v]).sort((a,b)=>a-b);
  return {neigh,cc,hash:pack(hist)+String.fromCharCode(65535)+pack(pal),base};
 }
 function iso(A,B){
  times.comparisons++;const cl=V.map(u=>V.filter(v=>A.cc[u]===B.cc[v]));if(cl.some(c=>!c.length))return null;
  const order=V.slice().sort((a,b)=>cl[a].length-cl[b].length),p=new Int8Array(n);p.fill(-1);
  function search(i,used){
   if(i===n)return true;const u=order[i];let dom=0;for(const v of cl[u])dom|=1<<v;dom&=~used;
   for(let j=0;dom&&j<i;j++){const x=order[j],px=p[x];let kk=dom;for(;kk;kk&=kk-1){let v=bit(kk);if(pc(A.neigh[u*n+x])!==pc(B.neigh[v*n+px]))dom&=~(1<<v);}
     for(let a=0;a<j;a++){let y=order[a],py=p[y],lk=B.neigh[px*n+py];dom&=A.neigh[x*n+y]&(1<<u)?lk:~lk;}}
   for(;dom;dom&=dom-1){const v=bit(dom);p[u]=v;if(search(i+1,used|(1<<v)))return true;times.backtracks++;}
   return false;
  }if(!search(0,0))return null;
  for(let i=0;i<rows.length;i++){const[a,b,c]=rows[i],j=idx(p[a],p[b],p[c]);if((A.base[i>>3]>>(i%8)&1)!==(B.base[j>>3]>>(j%8)&1))throw Error('bad permutation');}
  return Array.from(p);
 }
 for(let i=0;i<edits.length;i++){const [a,b,c]=edits[i],A=newGraph(a,b,c);let cs=cells.get(A.hash);if(!cs){cs=[];cells.set(A.hash,cs);}let key=-1,m=null;for(const id of cs){m=iso(A,reps[id].graph);if(m){key=id;break;}}
  if(key<0){key=reps.length;reps.push({graph:A,ref:i});cs.push(key);m=V.slice();}
  maps.push([key,i,m]);
 }
 return {stats:{labelled_witnesses:edits.length,isomorphism_classes:reps.length,coarse_invariant_groups:cells.size,...times},representative_source_edits:reps.map(r=>r.ref),maps};
}
function packEdits(ed){const b=new Uint8Array(ed.length*6);const view=new DataView(b.buffer);for(let i=0;i<ed.length;i++)for(let j=0;j<3;j++)view.setUint16(6*i+2*j,ed[i][j],true);return b;}
function packMaps(rows){const out=new Uint8Array(rows.length*(2+12));const v=new DataView(out.buffer);for(let i=0;i<rows.length;i++){let [id,j,pi]=rows[i];if(j!==i)throw Error('id order');v.setUint16(14*i,id,true);for(let p=0;p<18;p++){const k=p*5,offset=14*i+2+(k>>3);out[offset]|=(pi[p]<<(k%8))&255;if(k%8>3)out[offset+1]|=pi[p]>>(8-k%8);}}return out;}
function writeTier(base,ids,previous){const target=previous-1;const z=satSwitch(base,ids,previous),r=classifyNeighborMasks(base,z.surv,target);const d=new Uint8Array(102*r.representative_source_edits.length);r.representative_source_edits.forEach((j,k)=>{const [p,rem,add]=z.surv[j],h=base.slice(102*p,102*p+102);h[rem>>3]^=1<<(rem&7);h[add>>3]^=1<<(add&7);d.set(h,102*k);});const pref='tier'+target;const part={roster:d,edits:packEdits(z.surv),maps:packMaps(r.maps),representatives:Uint8Array.from(r.representative_source_edits.flatMap(i=>[i&255,i>>8]))};const hashes={};for(const [k,v] of Object.entries(part)){fs.writeFileSync(pref+'.'+k,v);hashes[k]=createHash('sha256').update(v).digest('hex');}delete z.surv;console.log(JSON.stringify({previous,target,switches:z,classification:r.stats,sha256:hashes}));return d;}
const base=new Uint8Array(zlib.gunzipSync(fs.readFileSync(process.argv[2])));if(createHash('sha256').update(base).digest('hex')!=='7b32490132d05356fe58feba0b3b10ca0baffa34466b122c025b96d955b0c09e')throw Error('wrong input');const one=writeTier(base,JSON.parse(fs.readFileSync(process.argv[3])),2);writeTier(one,[...Array(one.length/102).keys()],1);
