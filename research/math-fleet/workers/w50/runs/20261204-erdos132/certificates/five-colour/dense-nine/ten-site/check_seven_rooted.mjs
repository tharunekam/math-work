import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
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

function ternaryFoundation(raw,source,arity) {
 const all=raw.trim().split('\n').map(line=>{const[id,k,n,w]=line.split(/\s+/);return{id:+id,flag:k,n:+n,w}});
 const six=allSix(all.filter(r=>r.n===6&&r.flag==='K')),neg=new Map,forms=[];
 const chars=list=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=(names>>(3*c))&7;if(h===7){h=k++;names=(names&~(7<<(3*c)))|(h<<(3*c))}t=t*6+h;}return t};
 const normSix=list=>{let names=0x7fff,k=0,t=0;for(const c of list){let h=(names>>(3*c))&7;if(h===7){h=k++;if(k===5)return true;names=(names&~(7<<(3*c)))|(h<<(3*c))}t=t*4+h;}return six.has(t)};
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
function pairAtlas(raw,source,roots,n=7) {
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
 for(const r of roots){
  const old=[...r.word].map(Number),base=[0,0,0,0,0];old.forEach(c=>base[c]++);
  const vectors=r.spokes.map(code=>{const h=[0,0,0,0,0],v=Array.from({length:n},(_,i)=>Math.floor(code/5**i)%5);v.forEach(c=>h[c]++);return {code,v,h}}).filter(o=>o.h[4]>=1&&o.h[4]<=6-(9-n));
  const perm=[],N=vectors.length;
  const views=[2,3,4].map(k=>{
   const all=[];for(let mask=1;mask<1<<n;mask++){
   const S=Array.from({length:n},(_,j)=>j).filter(j=>mask>>j&1);if(S.length!==k)continue;
   const m=k+2,word=E[m].map(([i,j])=>j<k?old[index(n,S[i],S[j])]:i===k?-15:j===k?-1-S[i]:-8-S[i]);all.push(word);
   }return all;
  });
  for(let a=0;a<N;a++)for(let b=a;b<N;b++){
   const x=vectors[a],y=vectors[b],seen=base.map((c,j)=>c+x.h[j]+y.h[j]);
   if(seen[4]>6-(8-n))continue;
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
    const m=k+2;
    for(const view of views[k-2]){
     const vs=view.map(w=>w>=0?w:w===-15?0:w>=-7?x.v[-1-w]:y.v[-8-w]);
     for(let c=0;c<5;c++)if(mask>>c&1){vs[vs.length-1]=c;
      const key=chars(vs,m===6?4:5,m===6?4:6);
      if(m===6?(key!==-1&&!six.has(key)):neg[m].has(key))mask&=~(1<<c);
     }
     if(!mask)break;
    }if(!mask)break;
   }
   if(!mask)continue;
   for(let j=0;j<n;j++)for(const [p,q] of [[x,y],[y,x]]){
    let singles=0,doubles=0;
    for(let z=0;z<n;z++)if(z!==j){const bit=1<<(5*old[index(n,j,z)]+p.v[z]);doubles|=singles&bit;singles|=bit;}
    mask&=~(doubles>>(5*q.v[j])&31);
   }
   if(mask)perm.push([a,b,mask]);
  }
  out.push({id:r.id,word:r.word,codes:vectors.map(t=>t.code),pairs:perm});
 }
 return out;
}
function glueThree(groups){
const out=[];
const bit=k=>[0,1,2,3,4].filter(j=>k>>j&1),edges=n=>{const a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a.push([i,j]);return a},index=(n,i,j)=>i*(2*n-i-1)/2+j-i-1,E=edges(10);
for(const g of groups){
 const vectors=g.codes.map(w=>Array.from({length:7},(_,i)=>Math.floor(w/5**i)%5)),hist=v=>[0,1,2,3,4].map(c=>v.filter(x=>x===c).length),old=[...g.word].map(Number),base=hist(old),count=vectors.map(hist),adj=Array.from({length:vectors.length},()=>new Map),words=[];let tested=0;
 for(const [a,b,k]of g.pairs)adj[a].set(b,k);
 for(const [a,b,ab]of g.pairs)for(const [c,bc]of adj[b]){
   const ac=adj[a].get(c);if(!ac)continue;
   const now=base.map((w,i)=>w+count[a][i]+count[b][i]+count[c][i]);
   for(const x of bit(ab))for(const y of bit(ac))for(const z of bit(bc)){
    tested++;
    const t=now.slice();t[x]++;t[y]++;t[z]++;
    if(!t.every(e=>e>0)||t[4]>6||t.filter(e=>e>=11).length!==3||t[4]!==Math.min(...t.filter(e=>e<=10)))continue;
    const all=[vectors[a],vectors[b],vectors[c]],tail=[x,y,z];
    const word=E.map(([u,v])=>v<7?old[index(7,u,v)]:u<7?all[v-7][u]:tail[index(3,u-7,v-7)]).join('');
    words.push([g.codes[a],g.codes[b],g.codes[c],x,y,z,word]);
   }
 }
 out.push({id:g.id,tested,words});
}
return out;
}
function witnessFive(raw,groups){
 const C=raw.trim().split('\n').map(JSON.parse),dict=new Map,edges=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
 function perm(a){return a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(p=>[x,...p])):[[]]}
 const idx=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1},norm=a=>{const h=[...new Set(a)];return [a.map(v=>h.indexOf(v)).join(''),h]};
 for(let caseId=0;caseId<C.length;caseId++){
  const row=C[caseId];if(row.n!==5)continue;
  for(const p of perm([0,1,2,3,4])){
    const[k,h]=norm(edges.map(([a,b])=>row.pattern[idx(5,p[a],p[b])]));
    if(!dict.has(k))dict.set(k,{caseId,site:[0,1,2,3,4].map(x=>p.indexOf(x)),hue:h});
  }
 }
 const out=[];for(const g of groups)for(const [x,y,c,w0] of g.left){
  const w=[...w0].map(Number);let witness=null;
  for(let m=1;m<1024;m++){const t=Array.from({length:10},(_,i)=>i).filter(i=>m>>i&1);if(t.length!==5)continue;
   const [z,h]=norm(edges.map(([a,b])=>w[idx(10,t[a],t[b])])),row=dict.get(z);if(!row)continue;
   const sites=row.site.map(i=>t[i]),hues=row.hue.map((hue,i)=>[hue,h[i]]).sort((a,b)=>a[0]-b[0]).map(z=>z[1]);
   const word=edges.map(([i,j])=>w[idx(10,sites[i],sites[j])]);
   if(word.join('')!==C[row.caseId].pattern.map(r=>hues[r]).join(''))throw Error('wrong witness');
   witness={caseId:row.caseId,sites,hues};break;
  }
  out.push({root:g.id,x,y,c,w:w0,witness});
 }
 return out;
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
function runSeven(raw,source) {
 const signed=source.trim().split('\n').map(JSON.parse),facts=Object.fromEntries(signed.map((p,i)=>[i,p]).filter(([i,p])=>Math.max(...p.pattern)<5));
 if(Object.values(facts).some(q=>q.product.reduce((s,p)=>s+p[1],0)>4||q.terms.some(t=>t[3].some(c=>c[1].reduce((a,b)=>a+b,0)>1))))throw Error('Polynomial degree outside the audited coefficient encoding');
 const exact=checkIdentities(facts),roots=ternaryFoundation(raw,source,7),joins=pairAtlas(raw,source,roots,7),tri=glueThree(joins),front=tri.filter(g=>g.words.length).map(g=>({id:g.id,left:g.words.map(w=>[w[0],w[1],w[2],w[6]])}));
 const leaves=witnessFive(source,front);
 if(leaves.length!==3||leaves.some(q=>!q.witness))throw Error('incomplete final ternary obstruction set');
 return {roots:joins.map((g,i)=>({id:g.id,unary:roots[i].spokes.length,eligible:g.codes.length,pairs:g.pairs.length,triangles:tri[i].tested,complete:tri[i].words})),signed_identities:exact.length,total_gram_minors:exact.reduce((v,r)=>v+r.minors,0),terminals:leaves};
}
const here=dirname(fileURLToPath(import.meta.url));
function read(p,h){const x=readFileSync(p);if(createHash("sha256").update(x).digest("hex")!==h)throw Error("Input digest mismatch: "+p);return x.toString("utf8")}
const raw=read(process.argv[2]??resolve(here,"../../../models.tsv"),"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e");
const primary=read(process.argv[3]??resolve(here,"level5.jsonl"),"d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a");
console.log(JSON.stringify(runSeven(raw,primary),null,2));
