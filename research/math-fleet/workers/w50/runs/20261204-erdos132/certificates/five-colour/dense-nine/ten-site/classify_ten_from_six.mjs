import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {dirname,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
function edges(n) {
  const out = [];
  for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) out.push([i,j]);
  return out;
}
function index(n,a,b) {
  if (a>b) [a,b]=[b,a];
  return a*(2*n-1-a)/2+b-a-1;
}
function permutations(n) {
  const out=[];
  function walk(p) {
    if (p.length===n) { out.push(p); return; }
    for (let a=0; a<n; a++) if (!p.includes(a)) walk([...p,a]);
  }
  walk([]); return out;
}
function normalized(colours,marked=false) {
  const map=new Map;
  return colours.map(c => {
    if (marked && c===3) return 3;
    if (!map.has(c)) map.set(c,map.size);
    return map.get(c);
  }).join('');
}
function graphType(n,edges) {
  const g=Array.from({length:n},()=>[]);
  for (const [a,b] of edges) { g[a].push(b); g[b].push(a); }
  const seen=new Set, parts=[];
  for (let i=0; i<n; i++) if(!seen.has(i)) {
    const queue=[i], component=[];
    while(queue.length) {
      const a=queue.pop(); if(seen.has(a)) continue;
      seen.add(a); component.push(g[a].length); queue.push(...g[a]);
    }
    parts.push(component.sort().join(''));
  }
  return parts.sort().join('/');
}
const E=Array.from({length:11},(_,i)=>edges(i));
const S6=permutations(6), S7=permutations(7);
const faces={};
for (let n=6;n<=10;n++) {
  faces[n]=[];
  for(let mask=0;mask<1<<n;mask++) {
    const sites=Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1);
    if(sites.length===6) faces[n].push({sites,slots:E[6].map(([a,b])=>index(n,sites[a],sites[b]))});
  }
}
function allSix(retained) {
  const keys=new Set;
  for(const p of S6) {
    const slots=E[6].map(([a,b])=>index(6,p[a],p[b]));
    for(const s of retained) {
      const w=normalized(slots.map(j=>+s.w[j]));
      keys.add(parseInt(w,4));
    }
  }
  if(keys.size!==47306) throw Error('Unexpected six-site orbit inventory');
  return keys;
}
function obstruction(w,n,bank,checkCircles=true) {
  const d=(a,b)=>w[index(n,a,b)];
  for(let a=0;checkCircles&&a<n;a++) for(let b=a+1;b<n;b++) {
    let singles=0,doubles=0;
    for(let c=0;c<n;c++) if(c!==a&&c!==b) {
      const x=d(a,c),y=d(b,c), bit=1<<(5*x+y);
      if(doubles&bit) return {kind:'circles',centres:[a,b],colours:[x,y],
        sites:Array.from({length:n},(_,i)=>i).filter(i=>i!==a&&i!==b&&d(a,i)===x&&d(b,i)===y).slice(0,3)};
      doubles|=singles&bit; singles|=bit;
    }
  }
  for(const {sites,slots} of faces[n]) {
    let names=0x7fff,next=0,word=0;
    for(const pos of slots) {
      const c=w[pos]; let t=names>>(3*c)&7;
      if(t===7) {t=next++; if(next===5)break; names=names&~(7<<(3*c))|t<<(3*c);}
      word=4*word+t;
    }
    if(next<=4&&!bank.has(word)) return {kind:'missing-six',sites,word};
  }
  return null;
}

function ternaryFoundation(raw,source,arity,fiveSix=null) {
 const all=raw.trim().split('\n').map(line=>{const[id,k,n,w]=line.split(/\s+/);return{id:+id,flag:k,n:+n,w}});
 const six=allSix(all.filter(r=>r.n===6&&r.flag==='K')),neg=new Map,forms=[];
 const chars=list=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=(names>>(3*c))&7;if(h===7){h=k++;names=(names&~(7<<(3*c)))|(h<<(3*c))}t=t*6+h;}return t};
 const normSix=list=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=(names>>(3*c))&7;if(h===7){h=k++;if(k===5&&!fiveSix)return true;names=(names&~(7<<(3*c)))|(h<<(3*c))}t=t*(fiveSix?5:4)+h;}return fiveSix?fiveSix.has(t):six.has(t)};
 const certs=source.trim().split('\n').map(JSON.parse),nums=[4,5];
 for(const n of nums){
  const allowed=new Map,ps=permutations(n);for(let id=0;id<certs.length;id++){
   const t=certs[id];if(t.n!==n||Math.max(...t.pattern)>4)continue;
   for(const p of ps){const k=chars(E[n].map(([a,b])=>t.pattern[index(n,p[a],p[b])]));if(!allowed.has(k))allowed.set(k,id);}
  }
  neg.set(n,allowed);
 }
 const masks=[];
 for(let m=1;m<1<<arity;m++){
  const sorted=Array.from({length:arity},(_,i)=>i).filter(i=>m>>i&1);
  if(sorted.length>=3&&sorted.length<=5)masks.push(sorted);
 }
 function compute(r){
  const old=[...r.w].map(Number),slots=Array.from({length:arity},()=>[]);
  for(const s of masks){
    const k=s.length,n=k+1,layout=E[n].map(([i,j])=>j===k?-1-i:old[index(arity,s[i],s[j])]),table=new Uint8Array(5**k);
    for(let code=0;code<table.length;code++){
      const vals=layout.map(e=>e<0?Math.floor(code/5**(-1-e))%5:e);
      table[code]=n===6?normSix(vals):!neg.get(n).has(chars(vals));
    }
    slots[s.at(-1)].push([s,table]);
  }
  const result=[],v=Array(arity).fill(0);
  function dfs(j,code){
    if(j===arity){
      const w=E[arity+1].map(([a,b])=>b===arity?v[a]:old[index(arity,a,b)]);
      for(let a=0;a<=arity;a++)for(let b=a+1;b<=arity;b++){
       let singles=0,doubles=0;for(let i=0;i<=arity;i++)if(i!==a&&i!==b){const bit=1<<(5*w[index(arity+1,a,i)]+w[index(arity+1,b,i)]);if(doubles&bit)return;doubles|=singles&bit;singles|=bit;}
      }
      result.push(code);return;
    }
    for(let c=0;c<5;c++){
      v[j]=c;let good=true;
      for(const [s,t]of slots[j]){let r=0;for(let k=s.length-1;k>=0;k--)r=5*r+v[s[k]];if(!t[r]){good=false;break}}
      if(good)dfs(j+1,code+c*5**j);
    }
  }
  dfs(0,0);return {id:r.id,word:r.w,spokes:result};
 }
 for(const r of all.filter(s=>s.n===arity&&s.flag==='K'))forms.push(compute(r));
 return forms;
}
function pairAtlas(raw,source,roots,n=7,fiveSix=null) {
 const M=raw.trim().split('\n').map(line=>{const[id,k,n,w]=line.split(/\s+/);return{id:+id,flag:k,n:+n,w}});
 const six=allSix(M.filter(r=>r.n===6&&r.flag==='K'));
 const chars=(list,limit=5,base=6)=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=(names>>(3*c))&7;if(h===7){h=k++;if(k>limit)return -1;names=(names&~(7<<(3*c)))|(h<<(3*c))}t=t*base+h;}return t};
 const certs=source.trim().split('\n').map(JSON.parse),neg=[new Set,new Set,new Set,new Set,new Set,new Set];
 for(const n of [4,5]){
  const ps=permutations(n);for(const r of certs){if(r.n!==n||Math.max(...r.pattern)>4)continue;
   for(const p of ps)neg[n].add(chars(E[n].map(([a,b])=>r.pattern[index(n,p[a],p[b])])));
  }
 }
 const out=[];
 const sharedCache=new Map();
 function memPoly(k,oldWords,layout,t,u){let key=0;for(const h of oldWords)key=4*key+h;const label=k+"/"+key,base=5**k;let page=sharedCache.get(label);if(!page){page=new Uint8Array(base*base);sharedCache.set(label,page)}const q=t*base+u;if(page[q])return page[q]-1;const dv=(s,i)=>Math.floor(s/5**i)%5;const a=layout.map(h=>h>=0?h:h===-15?0:h>=-7?dv(t,-1-h):dv(u,-8-h));let valid=0;for(let c=0;c<5;c++){a[a.length-1]=c;const v=chars(a,k===4?(fiveSix?5:4):5,k===4?(fiveSix?5:4):6);if(k===4?(fiveSix?fiveSix.has(v):(v===-1||six.has(v))):!neg[k+2].has(v))valid|=1<<c;}page[q]=valid+1;return valid;}
 for(const r of roots){
  const old=[...r.word].map(Number),base=[0,0,0,0,0];old.forEach(c=>base[c]++);
  const vectors=r.spokes.map(code=>{const h=[0,0,0,0,0],v=Array.from({length:n},(_,i)=>Math.floor(code/5**i)%5);v.forEach(c=>h[c]++);return {code,v,h}}).filter(o=>o.h[4]>=1&&o.h[4]<=6-(9-n));
  const perm=[],N=vectors.length;
  const views=[2,3,4].map(k=>{
   const all=[];for(let mask=1;mask<1<<n;mask++){
   const S=Array.from({length:n},(_,j)=>j).filter(j=>mask>>j&1);if(S.length!==k)continue;
   const m=k+2,word=E[m].map(([i,j])=>j<k?old[index(n,S[i],S[j])]:i===k?-15:j===k?-1-S[i]:-8-S[i]);const O=E[k].map(([i,j])=>old[index(n,S[i],S[j])]),layout=E[m].map(([i,j])=>j<k?old[index(n,S[i],S[j])]:i===k?-15:j===k?-1-i:-8-i),key=O.reduce((a,b)=>4*a+b,0),keyName=k+"/"+key,scale=5**k;
    let page=sharedCache.get(keyName);if(!page){page=new Uint8Array(scale*scale);sharedCache.set(keyName,page)}
    const packed=vectors.map(v=>S.reduceRight((a,i)=>5*a+v.v[i],0));
    all.push({O,layout,page,scale,packed});
   }return all;
  });
  const kinds=new Map,list=[];for(const v of vectors){const key=v.h.join(".");if(!kinds.has(key)){kinds.set(key,list.length);list.push(v)}v.type=kinds.get(key);const B=[];for(let j=0;j<n;j++){let single=0,double=0;for(let k=0;k<n;k++)if(k!==j){const b=1<<(5*old[index(n,j,k)]+v.v[k]);double|=single&b;single|=b;}B.push(double);}v.double=B;}
  const bins=list.map(x=>list.map(y=>{   const seen=base.map((c,j)=>c+x.h[j]+y.h[j]);
   if(seen[4]>6-(8-n))return 0;
   let mask=0;
   for(let c=0;c<5;c++){
     const now=seen.map((v,j)=>v+(j===c));
     if(now[4]>6-(8-n))continue;
     for(let blue=0;blue<4;blue++){
       if(now[blue]+now[4]>12-(8-n))continue;
       let deficit=0;for(let i=0;i<4;i++)if(i!==blue)deficit+=Math.max(0,11-now[i]);
       if(deficit>45-(n+2)*(n+1)/2-(8-n))continue; mask|=1<<c;break;
     }
   }
return mask;}));
  for(let a=0;a<N;a++)for(let b=a;b<N;b++){
   const x=vectors[a],y=vectors[b];let mask=bins[x.type][y.type];
   if(!mask)continue;
   let ok=true;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    if(x.v[i]!==y.v[i]||x.v[j]!==y.v[j])continue;
    for(let z=0;z<n;z++)if(z!==i&&z!==j&&old[index(n,i,z)]===x.v[i]&&old[index(n,j,z)]===x.v[j]){ok=false;break}
    if(!ok)break;
   }
   if(!ok)continue;
   let one=0,two=0;for(let i=0;i<n;i++){const bit=1<<(5*x.v[i]+y.v[i]);if(two&bit){ok=false;break}two|=one&bit;one|=bit}
   if(!ok)continue;
   for(const k of [3,2,4]){
    for(const v of views[k-2]){
     const ca=v.packed[a],cb=v.packed[b],pos=ca*v.scale+cb,val=v.page[pos];
     mask&=val===0?memPoly(k,v.O,v.layout,ca,cb):val-1;
     if(!mask)break;
    }
    if(!mask)break;
   }
   if(!mask)continue;
   for(let j=0;j<n;j++) mask&=~((x.double[j]>>(5*y.v[j])|y.double[j]>>(5*x.v[j]))&31);
   if(mask)perm.push([a,b,mask]);
  }
  out.push({id:r.id,word:r.word,codes:vectors.map(t=>t.code),pairs:perm});
 }
 return out;
}
function redShapes() {
 const ans=Array.from({length:6},()=>new Set),P=[];
 function perm(u,v){if(u.length===5){P.push(u);return}for(let i=0;i<5;i++)if(!(v>>i&1))perm([...u,i],v|1<<i)}
 perm([],0);const add=(w,extra)=>{for(const p of P){let rowPart=0,tail=0;for(let n=1;n<=5;n++){
    const z=p[n-1];rowPart+=w[z]*32**(n-1);
    for(let j=0;j<n-1;j++){const a=p[j];if(extra&&((z===extra[0]&&a===extra[1])||(z===extra[1]&&a===extra[0])))tail+=2**((n-1)*(n-2)/2+j);}
    ans[n].add(1024*rowPart+tail);
 }}};
 const unit=[1,2,4,8,16];add(unit,null);
 for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){
   const path=unit.slice();path[j]|=1<<i;add(path,null);
   const triangle=unit.slice();triangle[i]=1<<j;add(triangle,[i,j]);
 }
 return ans;
}
function extendedTuples(raw,source,groups,n,stopAt=10-n,fiveSix=null){
 const models=raw.trim().split('\n').map(line=>{const[id,k,n,w]=line.split(/\s+/);return{id:+id,flag:k,n:+n,w}}),six=allSix(models.filter(r=>r.n===6&&r.flag==='K'));
 const norm=(list,max,base)=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=names>>(3*c)&7;if(h===7){h=k++;if(k>max)return -1;names=names&~(7<<(3*c))|h<<(3*c)}t=t*base+h}return t};
 const signed=source.trim().split('\n').map(JSON.parse),neg=[new Map,new Map,new Map,new Map,new Map,new Map];
 for(const m of [4,5]){const ps=permutations(m);for(let line=0;line<signed.length;line++){const q=signed[line];if(q.n!==m||Math.max(...q.pattern)>4)continue;
  for(const p of ps){const w=E[m].map(([a,b])=>q.pattern[index(m,p[a],p[b])]);neg[m].set(norm(w,5,6),line);}
 }}
 const hist=v=>[0,1,2,3,4].map(h=>v.filter(c=>c===h).length);
 function allows(h,newSites){
  const left=10-n-newSites,remain=45-(n+newSites)*(n+newSites-1)/2,red=h[4]+left;if(red>6)return false;
  for(let rare=0;rare<4;rare++){
   if(h[rare]>10||h[rare]+red>12)continue;
   let need=Math.max(0,red-h[rare]);for(let hue=0;hue<4;hue++)if(rare!==hue)need+=Math.max(0,11-h[hue]);
   if(need<=remain-left)return true;
  }
  return false;
 }
 const slices={};
 for(let k=3;k<=10-n;k++){
  const v=n+k,z=k-1;
  const place=[];
  for(let m=4;m<=6;m++){
    const subs=[];
    for(let mask=0;mask<1<<v;mask++){const s=Array.from({length:v},(_,i)=>i).filter(i=>mask>>i&1);
     if(s.length!==m||s.filter(i=>i>=n).length<3||s.at(-1)!==v-1)continue;
     subs.push(E[m].map(([i,j])=>index(v,s[i],s[j])));
    }
    place.push([m,subs]);
  }
  slices[k]=place;
 }
 const templates=n===5?redShapes():null;
 const output=[];
 for(const g of groups){
  const old=[...g.word].map(Number),base=hist(old),vec=g.codes.map(s=>Array.from({length:n},(_,k)=>Math.floor(s/5**k)%5)),hh=vec.map(hist),M=vec.length,adj=Array.from({length:M},()=>new Map);
  for(const [a,b,mask]of g.pairs)adj[a].set(b,mask);
  const checked={},valid={},final=[],stages={},red=vec.map(v=>v.reduce((mask,c,i)=>mask+(c===4?2**i:0),0));
  function validRed(verts,tail){if(!templates)return true;const rc=verts.reduceRight((v,i)=>32*v+red[i],0);const ec=tail.reduce((v,c,i)=>v+(c===4?2**i:0),0);return templates[verts.length].has(1024*rc+ec);}
  function grow(verts,tail,counts){
    const k=verts.length,largest=verts[k-1];
    for(const [c,first]of adj[largest]){
      const choices=verts.map(v=>adj[v].get(c)??0);if(choices.some(x=>!x))continue;
      const newCounts=counts.map((q,i)=>q+hh[c][i]);
      const vertices=verts.concat(c),t=k+1,m=n+t;
      function assign(j,cols){
       if(j<k){for(let z=0;z<5;z++)if(choices[j]>>z&1){newCounts[z]++;assign(j+1,cols.concat(z));newCounts[z]--;}return;}
       if(!validRed(vertices,[...tail,...cols]))return;
       checked[t]=(checked[t]??0)+1;
       if(!allows(newCounts,t))return;
       const colours=[...tail,...cols],w=E[m].map(([i,l])=>l<n?old[index(n,i,l)]:i<n?vec[vertices[l-n]][i]:colours[(l-n)*(l-n-1)/2+(i-n)]);
       // A tuple inherits all unary, binary and explicitly grown prefix restrictions.
       for(const [s,subsets]of slices[t])for(const slots of subsets){
         const ws=slots.map(i=>w[i]);if(s===6){const h=norm(ws,fiveSix?5:4,fiveSix?5:4);if(fiveSix?!fiveSix.has(h):(h!==-1&&!six.has(h)))return;}else if(neg[s].has(norm(ws,5,6)))return;
       }
       for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){let seen=0,two=0;
         for(let i=0;i<m;i++)if(i!==a&&i!==b){const e=1<<(5*w[index(m,a,i)]+w[index(m,b,i)]);if(two&e)return;two|=seen&e;seen|=e;}
       }
       valid[t]=(valid[t]??0)+1;
       if(t===10-n)final.push([vertices.map(i=>g.codes[i]),colours,w.join('')]);
       else if(t<stopAt)grow(vertices,colours,newCounts);
      }
      assign(0,[]);
    }
  }
  for(const [a,b,h]of g.pairs)for(let z=0;z<5;z++)if(h>>z&1){
    const totals=base.map((x,i)=>x+hh[a][i]+hh[b][i]+(z===i));
    if(validRed([a,b],[z])&&allows(totals,2))grow([a,b],[z],totals);
  }
  output.push({id:g.id,checked,valid,final});
 }
 return output;
}
function rootedFiveFromSix(parentRoots,level6){
 const pat=level6.patterns.filter(r=>Math.max(...r)<=4),index=(n,a,b)=>{if(b<a)[a,b]=[b,a];return a*(2*n-a-1)/2+b-a-1};
 const perms=n=>{const out=[];function walk(p,m){if(p.length===n){out.push(p);return}for(let i=0;i<n;i++)if(!(m>>i&1))walk([...p,i],m|1<<i)}walk([],0);return out},colours=perms(5);
 let S6=perms(6),keep=new Map(parentRoots.map(g=>[g.word,g.id])),bins=new Map(parentRoots.map(g=>[g.id,new Set]));
 const groups=new Map;for(const t of pat){
  for(const v of S6){
   const old=[],names=new Map;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const z=t[index(6,v[i],v[j])];if(!names.has(z))names.set(z,names.size);old.push(names.get(z));}
   const key=old.join('');if(!keep.has(key))continue;
   const id=keep.get(key),raw=v.slice(0,5).map(i=>t[index(6,i,v[5])]),unassigned=[0,1,2,3,4].filter(z=>!names.has(z)),free=[0,1,2,3,4].filter(z=>![...names.values()].includes(z));
   for(const p of colours){let ok=true;for(const [a,b]of names)if(p[a]!==b){ok=false;break}if(!ok)continue;
    const w=raw.reduceRight((q,c)=>q*5+p[c],0);
    bins.get(id).add(w);
   }
  }
 }
 return parentRoots.map(r=>({id:r.id,word:r.word,spokes:[...bins.get(r.id)].sort((a,b)=>a-b)}));
}
function fiveSixBank(source){
 const perms=n=>{const a=[];function f(p,m){if(p.length===n){a.push(p);return}for(let i=0;i<n;i++)if(!(m>>i&1))f(p.concat(i),m|1<<i)}f([],0);return a};
 const E=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)E.push([i,j]);const idx=(a,b)=>a>b?b*(11-b)/2+a-b-1:a*(11-a)/2+b-a-1;
 const sets=new Set;
 const ps=perms(6).map(p=>E.map(([a,b])=>idx(p[a],p[b])));
 const models=source.patterns.filter(w=>Math.max(...w)<=4);
 for(const w of models)for(const q of ps){let mask=0x7fff,k=0,s=0;
  for(const pos of q){const c=w[pos];let v=(mask>>(c*3))&7;if(v===7){v=k++;mask=(mask&~(7<<(3*c)))|(v<<(3*c));}s=s*5+v}
  sets.add(s);
 }
 return sets;
}
function checkIdentities(signed){
 function add(a,b,m=1n){const c=new Map(a);for(const [k,v]of b){const w=(c.get(k)??0n)+m*v;if(w)c.set(k,w);else c.delete(k)}return c}
 function mul(a,b){let c=new Map;for(const [i,x]of a)for(const [j,y]of b){const k=i+j,v=(c.get(k)??0n)+x*y;if(v)c.set(k,v);else c.delete(k)}return c}
 const unit=k=>new Map([[0,BigInt(k)]]),v=k=>new Map([[9**k,1n]]),sub=(a,b)=>add(a,b,-1n),pred=[];
 for(const [id,p]of Object.entries(signed)){
  let left=unit(p.scale),right=new Map;
  const n=p.n;
  function d(i,j){if(i===j)return new Map;if(i>j)[i,j]=[j,i];return v(p.pattern[i*(2*n-i-1)/2+j-i-1])}
  for(const [f,k]of p.product){const t=f.length===1?v(f[0]):sub(v(f[0]),v(f[1]));for(let j=0;j<k;j++)left=mul(left,t)}
  for(const [o,r,c,terms]of p.terms){
   const A=r.map(i=>c.map(j=>sub(add(d(o,i),d(o,j)),d(i,j))));
   const minor=(a,b)=>sub(mul(A[1][a],A[2][b]),mul(A[1][b],A[2][a]));
   const det=add(sub(mul(A[0][0],minor(1,2)),mul(A[0][1],minor(0,2))),mul(A[0][2],minor(0,1)));
   let pco=new Map;for(const [k,e]of terms)pco=add(pco,new Map([[e.reduce((a,x,i)=>a+x*9**i,0),BigInt(k)]]));
   right=add(right,mul(pco,det));
  }
  if(sub(left,right).size)throw Error('False signed polynomial identity '+id);
  pred.push({id:Number(id),minors:p.terms.length,nonzero_terms:left.size});
 }
 return pred;
}
function runConditional(raw,bankRaw,signedRaw) {
 const sixSource=JSON.parse(bankRaw),allSigned=signedRaw.trim().split('\n').map(JSON.parse);
 const signed=Object.fromEntries(allSigned.map((r,i)=>[i,r]).filter(([_,r])=>Math.max(...r.pattern)<=4));if(Object.values(signed).some(q=>q.product.reduce((s,p)=>s+p[1],0)>4||q.terms.some(t=>t[3].some(c=>c[1].reduce((a,b)=>a+b,0)>1))))throw Error('Polynomial degree mismatch');
 const poly=checkIdentities(signed),S=fiveSixBank(sixSource);if(S.size!==831805)throw Error('Incorrect labelled six-site orbit inventory');
 const roots=raw.trim().split('\n').map(line=>{const [id,flag,n,w]=line.split(/\s+/);return{id:+id,flag,arity:+n,word:w}});
 const fives=rootedFiveFromSix(roots.filter(q=>q.flag==='K'&&q.arity===5),sixSource),sixes=ternaryFoundation(raw,signedRaw,6,S);
 const stages={};
 for(const [n,anchors]of [[5,fives],[6,sixes]]){
  const out=[];
  for(let k=0;k<anchors.length;k+=24){
   const chosen=anchors.slice(k,k+24),pairs=pairAtlas(raw,signedRaw,chosen,n,S),grade=extendedTuples(raw,signedRaw,pairs,n,10-n,S);
   out.push(...grade.map((r,i)=>({...r,unary:chosen[i].spokes.length,eligible:pairs[i].codes.length,pairs:pairs[i].pairs.length})));
  }
  if(out.some(x=>x.final.length))throw Error('Unexpected ten-point counterexample');
  stages[n]=out;
 }
 return {premise:'Every six-site physically realizable word on at most five colours is in the displayed public six-site catalogue up to sites and palette.',retained_five_colour_six:1509,retained_smaller_six:111,permuted_six_words:S.size,red_template_prefixes:redShapes().map(s=>s.size),exact_gram_identities:poly.length,gram_minors:poly.reduce((s,q)=>s+q.minors,0),stages};
}
const folder=dirname(fileURLToPath(import.meta.url));
function read(p,h){const data=readFileSync(p);if(createHash('sha256').update(data).digest('hex')!==h)throw Error('Wrong input blob '+p);return data.toString('utf8')}
const raw=read(process.argv[2]??resolve(folder,'../../../models.tsv'),'896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e');
const six=read(process.argv[3]??resolve(folder,'L6.json'),'e0e78c34dde9ba90430b18cc3d81bbf24ecee4c318b7626d1c7c51239a3a9147');
const primary=read(process.argv[4]??resolve(folder,'level5.jsonl'),'d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a');
console.log(JSON.stringify(runConditional(raw,six,primary),null,2));
