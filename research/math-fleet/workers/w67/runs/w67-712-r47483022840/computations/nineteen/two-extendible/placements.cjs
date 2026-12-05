const fs=require('node:fs'); const zlib=require('node:zlib'); const {createHash}=require('node:crypto');
function colored(raw,survivors){const n=18,t=[],triId=new Int16Array(n*n*n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){let m=t.length;t.push([i,j,k]);for(let [a,b,c] of [[i,j,k],[j,i,k],[i,k,j],[k,i,j],[j,k,i],[k,j,i]])triId[(a*n+b)*n+c]=m;}const ngraph=raw.length/102;let parents=Array.from({length:ngraph},(_,i)=>t.filter((q,j)=>(raw[102*i+(j>>3)]>>(j&7))&1));let hist={},g=new Map();const pos=new Map();const cache=new Map();let viable=0;
for(let row=0;row<survivors.length;row++){const [base,e,f,w]=survivors[row],eg=t[e],fg=t[f];const common=eg.filter(x=>fg.includes(x));const oldTip=eg.find(x=>!fg.includes(x)),otherTip=fg.find(x=>!eg.includes(x));if(common.length!==2||w===oldTip||w===otherTip||common.includes(w))throw Error("roles");const ck=[base,e,w].join();let lens=cache.get(ck);if(!lens){const H=parents[base].filter(q=>q!==eg);if(H.length!==484)throw Error("parent");const K=H.filter(q=>!q.includes(w)),P=H.filter(q=>q.includes(w)).map(q=>q.filter(i=>i!==w));const deg=new Uint16Array(n),pair=new Uint8Array(n*n);for(const [a,b,c] of K){deg[a]++;deg[b]++;deg[c]++;for(const [x,y] of [[a,b],[a,c],[b,c]]){pair[x*n+y]++;pair[y*n+x]++;}}lens={K,P,deg,pair};cache.set(ck,lens);}
const {K,P,deg,pair}=lens;let C=K.length-394;if(C<0||C>17)continue;viable++;
for(let flip=0;flip<2;flip++){const U=[...Array(n).keys()].filter(q=>q!==w),role=Array.from({length:n},(_,i)=>common.includes(i)?0:i===oldTip?1+flip:i===otherTip?2-flip:3);
function colorsOf(keys){const uniq=[...new Set(U.map(i=>keys[i]))].sort();return [keys.map(s=>uniq.indexOf(s)),uniq.length];}
let [cc,parts]=colorsOf(role.map((x,i)=>x*160+deg[i]));
for(;;){const sig=cc.map((cv,u)=>String.fromCharCode(40+cv)+U.filter(j=>j!==u).map(j=>cc[j]*20+pair[u*n+j]).sort((a,b)=>a-b).map(x=>String.fromCharCode(32+x)).join(''));let [ny,c]=colorsOf(sig);cc=ny;if(c<parts)throw Error("non-refinement");if(c===parts||c===17){parts=c;break;}parts=c;}
const rc=U.map(v=>role[v]*32+cc[v]).sort((a,b)=>a-b);
const zz=K.map(q=>{let [a,b,c]=q.map(x=>cc[x]).sort((i,j)=>i-j);return (a*18+b)*18+c;}).sort((a,b)=>a-b);
const key=String.fromCharCode(...rc,65535,...zz);
let z=g.get(key);if(!z){z=[[],[]];g.set(key,z);}z[flip].push({idx:row,w,colors:cc,parts,C});
}}
let pairs=0,recs=new Set(),bound=0,matching=[],groups=0,largest=0;for(const x of g.values()){if(!x[0].length||!x[1].length)continue;groups++;pairs+=x[0].length*x[1].length;for(const side of x)for(const a of side)recs.add(a.idx);largest=Math.max(largest,x[0].length*x[1].length);matching.push(x);}
return {stats:{viable,all_inputs:survivors.length,key_count:g.size,matched_keys:groups,directed_pairs:pairs,surviving_distinguished_records:recs.size,largest_matched_product:largest},matching};
}
function glueMarked(raw,marked,groups){
 const n=18,order=17,trip=[],tridx=new Int16Array(n*n*n);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){const k=trip.length;trip.push([a,b,c]);for(const [i,j,l] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])tridx[(i*n+j)*n+l]=k;}
 const pop=m=>{m=m-((m>>>1)&0x55555555);m=(m&0x33333333)+((m>>>2)&0x33333333);return (((m+(m>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};const first=m=>31-Math.clz32(m&-m);
 const stats={matched_groups:groups.length,oriented_records:0,exact_core_isomorphism_representatives:0,distinct_link_combinations:0,degree_possible:0,available_possible:0,found:0};const positive=[];const byC={};const ledger=[];
 function edge(data,i,j,k){let z=tridx[(i*n+j)*n+k];return z!==data.e ? (raw[data.parent*102+(z>>3)]>>(z&7))&1 : 0;}
 function setup(r){const [parent,e,f,w]=marked[r.idx];return {...r,parent,e,f,w,verts:[...Array(n).keys()].filter(i=>i!==w)};}
 for(let gi=0;gi<groups.length;gi++){
  const G=groups[gi],base=setup(G[0][0]),bv=base.verts;const slots=new Map(bv.map((u,i)=>[u,i])),dK=base.verts.map(()=>0),third=new Int32Array(n*n); for(const i of bv)for(const j of bv)if(i!==j)for(const h of bv)if(h!==i&&h!==j&&edge(base,i,j,h))third[i*n+j]|=1<<h;
  for(let i=0;i<order;i++)for(let j=i+1;j<order;j++)for(let k=j+1;k<order;k++)if(edge(base,bv[i],bv[j],bv[k])){dK[i]++;dK[j]++;dK[k]++;}
  const k=(dK.reduce((s,v)=>s+v,0)/3)-394;if(k<0||k>17||k!==base.C)throw Error('wrong common-neighbor count');
  function placements(rs){
   let seen=new Map();
   for(const rr of rs){
    stats.oriented_records++;const S=setup(rr);if(S.C!==k)throw Error('unequal cores');const opts=S.verts.map(u=>bv.filter(v=>base.colors[v]===S.colors[u]));
    const orderOld=S.verts.slice().sort((u,v)=>opts[S.verts.indexOf(u)].length-opts[S.verts.indexOf(v)].length);
    const perm=new Int16Array(n);perm.fill(-1);const cand=orderOld.map(i=>opts[S.verts.indexOf(i)].reduce((s,v)=>s|(1<<v),0));
    const twin=orderOld.map(()=>-1);const complete=new Int32Array(n*n);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)for(let h=0;h<n;h++)if(h!==i&&h!==j&&edge(S,i,j,h))complete[i*n+j]|=1<<h;
    for(let i=0;i<order;i++){const u=orderOld[i];for(let j=i-1;j>=0;j--){const v=orderOld[j];if(S.colors[u]!==S.colors[v])continue;
      const dom=((1<<n)-1)&~((1<<u)|(1<<v));let same=true;for(let k=0;k<n;k++)if((dom&(1<<k))&&((complete[u*n+k]^complete[v*n+k])&dom)){same=false;break;}
      if(same){twin[i]=v;break;}
    }}

    function visit(depth,used){
      if(depth===order){
       stats.exact_core_isomorphism_representatives++;
       const adj=new Int32Array(order);
       for(let i=0;i<order;i++)for(let j=i+1;j<order;j++){const x=orderOld[i],y=orderOld[j];if(edge(S,S.w,x,y)){const a=slots.get(perm[x]),b=slots.get(perm[y]);adj[a]|=1<<b;adj[b]|=1<<a;}}
       const key=Array.from(adj).join(',');if(!seen.has(key))seen.set(key,{adj,deg:adj.map(pop),record:S.idx,trans:Array.from(perm)});
       return;
      }
      const u=orderOld[depth];
      let available=cand[depth]&~used;if(twin[depth]>=0)available&=~((1<<(perm[twin[depth]]+1))-1);
      for(let a=0;available&&a<depth;a++)for(let b=0;available&&b<a;b++){const i=orderOld[a],j=orderOld[b];const bs=third[perm[i]*n+perm[j]];available&=(complete[i*n+j]&(1<<u))?bs:~bs;}
      for(;available;available&=available-1){const v=first(available);perm[u]=v;visit(depth+1,used|(1<<v));perm[u]=-1;}
    };visit(0,0);
   }
   return Array.from(seen.values());
  }
  const left=placements(G[0]),right=placements(G[1]);let tested=0,pass=0;
  for(const p of left)for(const q of right){
   stats.distinct_link_combinations++;tested++;byC[k]=(byC[k]||0)+1;
   let fixed=0,bad=false;const both=new Int32Array(order);
   for(let i=0;i<order;i++){both[i]=p.adj[i]&q.adj[i];const d=dK[i]+p.deg[i]+q.deg[i];if(d<89){bad=true;break;}if(d===89)fixed|=1<<i;}
   if(bad||pop(fixed)>k)continue;let avoid=0;for(let m=fixed;m;m&=m-1){const i=first(m);avoid|=both[i];}
   if(avoid&fixed)continue;stats.degree_possible++;let choices=((1<<order)-1)&~(fixed|avoid);
   function search(s,avail,t){if(!t)return s;while(pop(avail)>=t){const i=first(avail);avail&=~(1<<i);const hit=search(s|(1<<i),avail&~both[i],t-1);if(hit>=0)return hit;}return -1;}
   if(pop(choices)<k-pop(fixed))continue;stats.available_possible++;
   const C=search(fixed,choices,k-pop(fixed));if(C<0)continue;pass++;
   const E=[];for(let i=0;i<order;i++)for(let j=i+1;j<order;j++){for(let l=j+1;l<order;l++)if(edge(base,bv[i],bv[j],bv[l]))E.push([i,j,l]);if(p.adj[i]&(1<<j))E.push([i,j,17]);if(q.adj[i]&(1<<j))E.push([i,j,18]);}for(let i=0;i<order;i++)if(C&(1<<i))E.push([i,17,18]);
   const name=(a,b,c)=>a*19*19+b*19+c, el=new Set(E.map(s=>name(...s)));if(el.size!==574)throw Error('edge count');
   for(let a=0;a<19;a++)for(let b=a+1;b<19;b++)for(let c=b+1;c<19;c++)if(el.has(name(a,b,c)))for(let d=c+1;d<19;d++)if(el.has(name(a,b,d))&&el.has(name(a,c,d))&&el.has(name(b,c,d)))throw Error('tetrahedron');
   positive.push({group:gi,marks:[p.record,q.record],vertices:bv,permutations:[p.trans,q.trans],C,edges:E});stats.found++;
  }
  ledger.push([gi,k,G[0].length,G[1].length,left.length,right.length,tested,pass]);
 }
 return {stats,byC,positive,ledger};
}
const raw=zlib.gunzipSync(fs.readFileSync(process.argv[2])); if(createHash('sha256').update(raw).digest('hex')!=='c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257')throw Error('unexpected catalogue'); const candidates=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));const sections=colored(raw,candidates);const answer=glueMarked(raw,candidates,sections.matching);answer.color_stats=sections.stats;fs.writeFileSync(process.argv[4],JSON.stringify(answer)+'\n');console.log(JSON.stringify(answer.stats));
