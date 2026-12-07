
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

import fs from "node:fs";
import crypto from "node:crypto";
const [geometry,rules,tables,packet]=process.argv.slice(2);
const verify=(p,hash)=>{const a=fs.readFileSync(p);if(crypto.createHash("sha256").update(a).digest("hex")!==hash)throw Error("input hash failed");return a.toString("ascii")};
const table=verify(tables,"42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36");
const model=build(verify(geometry,"fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"),verify(rules,"c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d"),table);
const proof=JSON.parse(fs.readFileSync(packet)),lines=table.split("\n"),keys=lines.slice(1,1+Number(lines[0])).map(s=>Number(s.split(" ")[0]));
const equal=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error("distinct catalogue values");};
const sum=(a,b)=>{let x=0;for(let w=1;w<2187;w*=3)x+=w*((Math.floor(a/w)%3+Math.floor(b/w)%3)%3);return x;};
const pm=x=>Math.min(x,sum(x,x));
function attest(state,group,forbidden,claim,commonClaim,allIds){
  const domain=model.groups[group].filter(i=>model.fit(state,i));equal(domain,allIds);
  const common=model.M[domain[0]].o.filter(x=>domain.every(id=>model.M[id].o.includes(x))).map(i=>model.axes[i]);equal(common,commonClaim);
  const bank=new Map();
  for(const id of domain){
    const choices=model.allowed(state,id);
    for(let o=0;o<model.M[id].sig.length;++o)if(choices&(1<<o))for(const index of model.M[id].sig[o]){
      const key=keys[index];if(!bank.has(key))bank.set(key,new Set());bank.get(key).add(id);
    }
  }
  const results=[];
  for(const [key,set] of bank){
    if(Array.from(set).some(id=>!forbidden.has(id)))continue;
    const axis=Math.floor(key/2187),t=key%2187;
    const span=[axis,pm(t),pm(sum(axis,t)),pm(sum(axis,sum(t,t)))].sort((x,y)=>x-y);
    const commonLine=span.filter(x=>common.includes(x));if(!commonLine.length)continue;
    results.push({key,axis,sum:t,vector_support:span,common_nonshort:commonLine,all_previous_carriers:[...set]});
  }
  equal(results.sort((a,b)=>a.key-b.key),claim);
}
const c=model.initial(),p=proof.group15,q=proof.group45;
attest(c,6,new Set([1572]),p.three_antecedents_forcing_selected_mark,p.compulsory_ordinary_directions,p.surviving_ids);
model.select(c,1572);
equal(model.M[1572].sig.map(s=>s.map(i=>[Math.floor(keys[i]/2187),keys[i]%2187])),p.complete_local_signed_orientations);
const excluded=new Set(Object.keys(q.excluded_case_commits).map(s=>parseInt(s.split("/").pop(),10)));
attest(c,13,excluded,q.consequent_absent_long_families,q.compulsory_ordinary_directions,q.admissible_before_exact_exclusions);
equal(p.three_antecedents_forcing_selected_mark.flatMap(a=>q.consequent_absent_long_families.map(b=>[a.key,b.key])),proof.rooted_signed_incompatibilities);
console.log(JSON.stringify({eligible_group15:p.surviving_ids.length,eligible_group45:q.admissible_before_exact_exclusions.length,whole_long_families:q.consequent_absent_long_families.length,rooted_signed_pairs:proof.rooted_signed_incompatibilities.length}));
