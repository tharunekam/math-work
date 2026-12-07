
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


function search(model,path,limit){
 const {M,N,G,groups,shortRows,ordRows,pairsRows,sec,ss,full,allow,initial,fit,cross,allowed,select}=model;
 let base=initial(),ok=M.map((_,i)=>fit(base,i)),root=initial();for(let i of path)select(root,i);
 function geo(m){if(m.g.some(x=>root.groups[x]))return false;for(let x of m.p)if(root.forbid[x])return false;for(let x of m.o)if(root.occ[x])return false;for(let x of m.pair)if(root.present[x])return false;return true;}
 const index=new Int32Array(M.length).fill(-1),rows=[];
 for(let i=0;i<M.length;i++)if(ok[i]&&geo(M[i])){index[i]=rows.length;rows.push(i);}
 const size=rows.length,W=(size+31)>>>5,all=new Uint32Array(W).fill(0xffffffff);if(size%32)all[W-1]=2**(size%32)-1;
 const groupRaw=Array.from({length:G},()=>new Uint32Array(W));
 const local=xs=>xs.map(i=>index[i]).filter(i=>i>=0);
 const sp=shortRows.map(local),op=ordRows.map(local),pp=pairsRows.map(local);
 for(let i=0;i<size;i++)for(let g of M[rows[i]].g)groupRaw[g][i>>>5]|=1<<(i%32);
 const gwords=groupRaw.map(a=>Array.from({length:W},(_,i)=>i).filter(i=>a[i]));
 function remove(a,arr){for(let k=0;k<arr.length;k++){let i=arr[k];a[i>>>5]&=~(1<<(i%32));}}
 const compatibility=rows.map(id=>{
    let r=M[id],v=all.slice();for(let g of r.g)for(let w of gwords[g])v[w]&=~groupRaw[g][w];
    for(let x of r.o){remove(v,sp[x]);remove(v,op[x]);}
    for(let x of r.p){remove(v,op[x]);remove(v,pp[x]);for(let y of ss[x])remove(v,sp[y]);}
    for(let x of r.pair)remove(v,sp[x]);
    return v;
 });
 const maxdepth=G+1, ub=Array.from({length:maxdepth},()=>new Uint32Array(W)),gcounts=Array.from({length:maxdepth},()=>new Int32Array(G)),candidate=Array.from({length:maxdepth},()=>new Int32Array(size)),scratch=new Int32Array(size);
 ub[0].set(all);const pos=root.shorts.slice(),seen=root.present.slice(),covered=root.groups.slice(),ids=root.ids.slice(),opts=Array.from({length:maxdepth},()=>new Int32Array(G+1));opts[0].set(root.opts);
 function bcount(v){v-=(v>>>1)&0x55555555;v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
 function signed(j,d){let id=rows[j],m=M[id],I=id*N,op=cross(full[id],id,id);for(let k=0;k<pos.length && op;k++)op&=allow[I+pos[k]];if(!op)return 0;
    for(let k=0;k<ids.length;k++)if(!cross(opts[d][k],ids[k],id))return 0;return op;
 }
 function domain(g,lim,out,d){let u=ub[d],count=0,raw=groupRaw[g],ws=gwords[g];for(let t=0;t<ws.length;t++){let w=ws[t],v=(raw[w]&u[w])>>>0;while(v){let j=(w<<5)+31-Math.clz32(v&-v);v=(v&(v-1))>>>0;if(signed(j,d)){out[count++]=j;if(count>=lim)return count;}}}return count;}
 const best8=new Uint8Array(8);
 function pick(d){let count=gcounts[d],u=ub[d],nn=0;
   for(let g=0;g<G;g++)if(!covered[g]){let c=0,ws=gwords[g],raw=groupRaw[g];for(let j=0;j<ws.length;j++){let w=ws[j];c+=bcount(u[w]&raw[w]);}if(!c)return [g,0];
     count[g]=c;let i=nn;while(i>0 && c<count[best8[i-1]]){if(i<8)best8[i]=best8[i-1];--i;}if(i<8)best8[i]=g;if(nn<8)nn++;
   }if(!nn)return [-1,0];let g=best8[0],n=domain(g,size+1,candidate[d],d);
   for(let q=1;q<nn&&n>0;q++){let h=best8[q],v=domain(h,n,scratch,d);if(v<n){n=v;g=h;candidate[d].set(scratch.subarray(0,n));}}
   return [g,n];}
 let bytes=[],leaves=0,nodes=0,expanded=0,firstIncomplete=null,frontier=[],depth=0;
 const anc=path.slice(),open0=path.length;
 function dfs(d){nodes++;depth=Math.max(depth,ids.length);let [g,n]=pick(d);if(g<0)throw Error('complete 37-group witness '+anc);bytes.push(g);
   if(!n){++leaves;return;}expanded++;
   const next=ub[d+1],cur=ub[d];
   for(let j=0;j<n;j++){let loc=candidate[d][j],id=rows[loc],m=M[id];anc.push(id);
      if(nodes>=limit){frontier.push(anc.slice());anc.pop();continue;}
      let inherited=opts[d],updated=opts[d+1],start=pos.length;for(let k=0;k<ids.length;k++)updated[k]=cross(inherited[k],ids[k],id);
      updated[ids.length]=signed(loc,d);ids.push(id);for(let x of m.g)covered[x]=1;
      const pair=compatibility[loc];for(let w=0;w<W;w++)next[w]=cur[w]&pair[w];
      for(let x of m.p){if(seen[x])continue;for(let k=0;k<pos.length;k++){let off=2*(x*N+pos[k]);remove(next,sp[sec[off]]);remove(next,sp[sec[off+1]]);}seen[x]=1;pos.push(x);}
      dfs(d+1);
      while(pos.length>start)seen[pos.pop()]=0;for(let x of m.g)covered[x]=0;ids.pop();anc.pop();
   }
 }
 dfs(0);
 return {nodes,leaves,expanded,depth,frontier,proof:Uint8Array.from(bytes),rootChoices:size};
}


import fs from "node:fs";
import crypto from "node:crypto";
const [geomPath,rulesPath,signedPath,rowText,limitText,outputBin,...continuation] = process.argv.slice(2);
if (!outputBin) throw Error("Run node signed-exact.mjs full-unpointed.txt constraints.txt signed-families.txt ROW NODE_LIMIT TREE.bin [additional stable row IDs]");
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const checked=(name,hash)=>{const data=fs.readFileSync(name);if(sha(data)!==hash)throw Error("input SHA mismatch: "+name);return data.toString("ascii");};
const M=build(
  checked(geomPath,"fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"),
  checked(rulesPath,"c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d"),
  checked(signedPath,"42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36")
);
const row=Number(rowText),limit=Number(limitText);
if(!Number.isSafeInteger(limit)||limit<=0)throw Error("node budget must be a positive integer");
const path=[1572,row,...continuation.map(Number)];
const result=search(M,path,limit);
fs.writeFileSync(outputBin,result.proof);
delete result.proof;
result.qualified_root="D(112)=1637";
result.fixed_path=path.map(id=>M.describe(id));
result.preorder_sha256=sha(fs.readFileSync(outputBin));
result.status=result.frontier.length?"continuations remain":"complete exclusion";
fs.writeFileSync(outputBin+".json",JSON.stringify(result)+"\n");
console.log(result.status,result.nodes,result.leaves,result.frontier.length,result.preorder_sha256);
