
function build(geo,rules,table){
 const parse=s=>s.trim().split(/\s+/).map(Number);
 const lines=geo.trim().split('\n'),axes=parse(lines[0]),N=axes.length,nm=Number(lines[2]),G=37;
 const dense=new Int16Array(2187);dense.fill(-1);
 function vadd(a,b){let r=0;for(let w=1;w<2187;w*=3)r+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return r;}
 const neg=Int16Array.from({length:2187},(_,i)=>vadd(i,i));axes.forEach((p,i)=>{dense[p]=dense[neg[p]]=i;});
 const nsec=N*N,sec=new Int16Array(2*nsec);
 for(let i=1;i<N;i++)for(let j=0;j<i;j++){let idx=2*(i*N+j),rev=2*(j*N+i);sec[idx]=sec[rev]=dense[vadd(axes[i],axes[j])];sec[idx+1]=sec[rev+1]=dense[vadd(axes[i],neg[axes[j]])];}
 const M=[],shortRows=Array.from({length:N},()=>[]),ordRows=Array.from({length:N},()=>[]),pairsRows=Array.from({length:N},()=>[]);
 const groups=Array.from({length:G},()=>[]);
 for(let i=0;i<nm;i++){
   const [h,q,gm,...ax]=parse(lines[i+3]),p=[],o=[],g=[],pair=[];
   ax.forEach((x,j)=>{if(q&(1<<j)){p.push(x);shortRows[x].push(i);}else{o.push(x);ordRows[x].push(i);}});
   for(let j=0;j<G;j++)if(Math.floor(gm/2**j)%2){g.push(j);groups[j].push(i);}
   for(let j=1;j<4;j++)for(let k=0;k<j;k++){let off=2*(N*p[j]+p[k]);for(let z=off;z<off+2;z++){pair.push(sec[z]);pairsRows[sec[z]].push(i);}}
   M.push({h,q,p,o,pair,g,ax,gm,sig:[]});
 }
 const ru=parse(rules);let k=0;function nums(){let n=ru[k++];k+=n;return ru.slice(k-n,k);}
 let fixedLong=nums(),dropped=nums(),nb=ru[k++];let ss=Array.from({length:N},()=>new Set());
 while(nb--){let a=ru[k++],b=ru[k++];ss[a].add(b);ss[b].add(a);}
 let forced=nums(),anchors=parse(lines[1]).slice(1);
 const ts=table.trim().split('\n'),nf=Number(ts[0]);let bad=[];
 for(let i=0;i<nf;i++){let [key,len,...xs]=parse(ts[i+1]);if(len!==xs.length)throw Error('family');bad.push(xs);}
 let rest=parse(ts.slice(nf+1).join(' '));k=0;let prior=rest[k++],pins=rest.slice(k,k+prior);k+=prior;
 let count=rest[k++],full=new Uint32Array(nm),allow=new Uint32Array(nm*N);
 for(let r=0;r<count;r++){let id=rest[k++],h=rest[k++],q=rest[k++],n=rest[k++];if(M[id].h!==h||M[id].q!==q)throw Error('table');
    let f=full[id]=(1<<n)-1;allow.fill(f,id*N,(id+1)*N);
    for(let o=0;o<n;o++){let fs=rest.slice(k,k+3);k+=3;M[id].sig.push(fs);for(let fi of fs)for(let x of bad[fi])allow[id*N+x]&=~(1<<o);}
 }
 if(k!=rest.length)throw Error('trailing signed data');
 const blocked=new Uint8Array(N);for(let a of fixedLong)blocked[a]=1;for(let f of pins)for(let a of bad[f])blocked[a]=1;
 const badRows=new Uint8Array(nm);for(let id of dropped)badRows[id]=1;
 function fit(c,id){
  let m=M[id];if(badRows[id]||!full[id]||m.g.some(x=>c.groups[x]))return false;
  for(let a of m.p)if(c.forbid[a]||blocked[a])return false;for(let a of m.o)if(c.occ[a])return false;
  for(let a of m.pair)if(c.present[a])return false;
  for(let j=0;j<4;j++)for(let z=0;z<j;z++)if(ss[m.p[j]].has(m.p[z]))return false;
  return allowed(c,id)!==0 && c.ids.every((j,k)=>cross(c.opts[k],j,id)!==0);
 }
 function cross(a,j,id){const p=M[id].p,I=j*N;return a&allow[I+p[0]]&allow[I+p[1]]&allow[I+p[2]]&allow[I+p[3]];}
 function allowed(c,id){let a=cross(full[id],id,id);for(let x of c.shorts)a&=allow[id*N+x];return a;}
 function initial(){let c={opts:[],ids:[],shorts:[],occ:new Uint8Array(N),present:new Uint8Array(N),forbid:blocked.slice(),groups:new Uint8Array(G)};
   for(let a of anchors)addShort(c,a);for(let id of forced)select(c,id);return c;
 }
 function addShort(c,a){if(c.present[a])return;for(let x of c.shorts){let ix=2*(a*N+x);c.forbid[sec[ix]]=1;c.forbid[sec[ix+1]]=1;}for(let x of ss[a])c.forbid[x]=1;c.present[a]=c.occ[a]=1;c.shorts.push(a);}
 function select(c,id){if(!fit(c,id))throw Error('bad marked path '+id);
   let o=allowed(c,id);for(let p=0;p<c.ids.length;p++)c.opts[p]=cross(c.opts[p],c.ids[p],id);c.ids.push(id);c.opts.push(o);
   for(let x of M[id].p)addShort(c,x);for(let x of M[id].o)c.occ[x]=c.forbid[x]=1;for(let g of M[id].g)c.groups[g]=1;
 }
 function describe(id){let m=M[id];return {id,host:m.h,quadrangle:m.q,short_axes:m.p.map(i=>axes[i]),ordinary_axes:m.o.map(i=>axes[i])};}
 return {N,G,nm,M,groups,shortRows,ordRows,pairsRows,sec,ss,allow,full,blocked,badRows,fit,allowed,cross,initial,select,describe,axes};
}

function directReplay(model,ids,bytes) {
  const root=model.initial();
  for(const id of ids)model.select(root,id);
  const groups=model.groups.map(rows=>rows.filter(id=>model.fit(root,id)));
  const clone=c=>({
    groups:c.groups.slice(),optCount:c.optCount,opts:c.opts.slice(),
    ids:c.ids.slice(),shorts:c.shorts.slice(),occ:c.occ.slice(),
    forbid:c.forbid.slice(),present:c.present.slice()
  });
  let used=0,leaves=0,maxSelected=0;
  function step(c){
    let g=bytes[used++];
    if(g===undefined||g>=model.G||c.groups[g])throw Error("invalid or prematurely terminated preorder");
    let n=0;
    maxSelected=Math.max(maxSelected,c.ids.length);
    for(const id of groups[g]){
      if(!model.fit(c,id))continue;
      ++n;
      let next=clone(c);
      model.select(next,id);
      step(next);
    }
    if(!n)leaves++;
  }
  step(root);
  if(used!==bytes.length)throw Error("unconsumed or missing proof bytes");
  return {nodes:used,empty_mandatory_domains:leaves,max_selected_marks:maxSelected};
}

import fs from "node:fs";
import crypto from "node:crypto";
import zlib from "node:zlib";
const [geometry,restrictions,table,certificate,...extra]=process.argv.slice(2);
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const checked=(file,h)=>{let b=fs.readFileSync(file);if(sha(b)!==h)throw Error("input digest mismatch");return b.toString("ascii");};
const model=build(checked(geometry,"fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"),checked(restrictions,"c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d"),checked(table,"42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36"));
const input=fs.readFileSync(certificate);
let proof,ids;
if(certificate.endsWith(".json")){
  const receipt=JSON.parse(input);
  proof=zlib.inflateSync(Buffer.from(receipt.preorder_zlib_base64,"base64"));
  if(sha(proof)!==receipt.preorder_raw_sha256)throw Error("proof digest mismatch");
  ids=receipt.marks.map(m=>m.id);
  for(const pre of receipt.marks)if(JSON.stringify(model.describe(pre.id))!==JSON.stringify(pre))throw Error("marked coordinates mismatch");
}else{
  proof=certificate.endsWith(".gz")?zlib.gunzipSync(input):input;
  ids=[1572,...extra.map(Number)];
}
console.log(JSON.stringify({...directReplay(model,ids,proof),preorder_sha256:sha(proof)}));
