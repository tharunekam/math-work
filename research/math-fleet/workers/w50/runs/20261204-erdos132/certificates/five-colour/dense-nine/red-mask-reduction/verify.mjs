import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
function read(path,expected){const s=readFileSync(path,'utf8');if(digest(s)!==expected)throw Error('Input mismatch '+path);return s;}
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
const E=Array.from({length:10},(_,i)=>edges(i));
const S6=permutations(6), S7=permutations(7);
const faces={};
for (let n=6;n<=9;n++) {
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
function tag(r,rare) {
  const ordinary=new Map;
  return [...r.w].map(x=> {
    const c=+x; if(c===rare)return 3;
    if(!ordinary.has(c))ordinary.set(c,ordinary.size);
    return ordinary.get(c);
  });
}

function lowerBins(raw) {
  const rows=raw.trim().split(/\n/).map(s=>{const[id,k,n,w]=s.split(/\s+/);return{id:+id,tag:k,n:+n,w}});
  const cubic=[{id:6000,tag:'K',n:3,w:'000'},{id:6001,tag:'K',n:3,w:'001'},{id:6002,tag:'K',n:3,w:'012'}];
  const all=[...rows,...cubic];
  function idx(n,a,b){if(a>b)[a,b]=[b,a];return a*(2*n-1-a)/2+b-a-1}
  function perms(n){const A=[];function f(p,m){if(p.length===n){A.push(p);return;}for(let i=0;i<n;i++)if(!(m&1<<i))f([...p,i],m|1<<i)}f([],0);return A}
  const colours=perms(4),out={};
  for(const m of [3,4]){
    const src=all.filter(r=>r.tag==='K'&&r.n===m+1), bases=new Map(all.filter(r=>r.tag==='K'&&r.n===m).map(r=>[r.w,r]));
    const buckets=new Map;
    for(const r of src)for(const p of perms(m+1)){
      const s=p.slice(0,-1),v=p[m], face=[];
      for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)face.push(+r.w[idx(m+1,s[i],s[j])]);
      const distinct=[...new Set(face)],key=face.map(i=>distinct.indexOf(i)).join(''),base=bases.get(key);
      if(!base)continue;const b=buckets.get(base.id)??new Map;buckets.set(base.id,b);
      for(const h of colours)if(face.every((u,k)=>h[u]===+key[k])){
        const w=s.map(i=>h[+r.w[idx(m+1,i,v)]]).join('');if(!b.has(w))b.set(w,[r.id,p,h]);
      }
    }
    out[m]=[...buckets].map(([id,b])=>[id,[...b].sort(([a],[c])=>a<c?-1:a>c?1:0)]);
  }
  return out;
}
function reducedHighRows(catalogue,levels,lower,weights){
 const rows=catalogue.trim().split(/\n/).map(s=>{const [id,f,n,w]=s.split(/\s+/);return{id:+id,f,n:+n,w}});
 function edges(n){const r=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)r.push([a,b]);return r}
 function idx(n,a,b){if(a>b)[a,b]=[b,a];return a*(2*n-1-a)/2+b-a-1}
 function perms(n){const r=[];function visit(p,m){if(p.length===n){r.push(p);return}for(let i=0;i<n;i++)if(!(m&1<<i))visit([...p,i],m|1<<i)}visit([],0);return r}
 const groups={};for(let n=4;n<=7;n++){const lookup=new Map,parents=new Map(rows.filter(t=>t.f==='K'&&t.n===n).map(t=>[t.w,t.id]));
   groups[n]={edges:edges(n),orders:perms(n),lookup,parents,bins:new Map(n===4?lower[4]:levels[n+2].spokes)};
 }
 function canonical(sub,root){
  const n=sub.length,g=groups[n],initial=g.edges.map(([a,b])=>root[idx(7,sub[a],sub[b])]),k=initial.join('');
  if(g.lookup.has(k))return g.lookup.get(k);
  for(const p of g.orders){
   const v=g.edges.map(([a,b])=>initial[idx(n,p[a],p[b])]),h=[-1,-1,-1,-1];let nxt=0;
   const normalized=v.map(c=>{if(h[c]<0)h[c]=nxt++;return h[c]}).join('');
   if(!g.parents.has(normalized))continue;
   for(let c=0;c<4;c++)if(h[c]<0)h[c]=nxt++;
   const result={id:g.parents.get(normalized),sites:p,palette:h};g.lookup.set(k,result);return result;
  }throw Error('Unrepresented induced anchor '+sub+'/'+root);
 }
 const out=[],sum={};
 for(const q of weights.filter(q=>q.id!==5470)){
  const r=rows[q.id], oldNames=new Map,base=[...r.w].map(c=>+c===q.rare?3:(oldNames.has(c)?oldNames.get(c):((oldNames.set(c,oldNames.size)),oldNames.get(c))));
  const hb=[0,0,0,0,0];for(const c of base)hb[c]++;
  const masks=[],credible=[];
  for(let mask=0;mask<128;mask++){
   const sub=Array.from({length:7},(_,j)=>j).filter(j=>!(mask&1<<j)),red=7-sub.length;
   if(sub.length<4)continue;
   if(red+hb[3]>6||sub.length*Math.max(...q.weight)<q.level)continue;
   const chart=canonical(sub,base),spokes=groups[sub.length].bins.get(chart.id)??[];
   let feasible=0;
   for(const [s] of spokes){
    const row=Array(7).fill(4);for(let j=0;j<sub.length;j++)row[sub[chart.sites[j]]]=chart.palette.indexOf(+s[j]);
    const h=hb.slice(),fresh=[0,0,0,0,0];for(const c of row){h[c]++;fresh[c]++;}
    if(h[3]+h[4]>6||[0,1,2].reduce((s,k)=>s+Math.max(0,10-h[k]),0)>8||q.weight.reduce((s,c,k)=>s+c*fresh[k],0)<q.level)continue;
    feasible++;credible.push(row.reduce((a,c,i)=>a+c*5**i,0));
   }
   masks.push([mask,chart.id,sub.map((_,i)=>sub[chart.sites[i]]),chart.palette,spokes.length,feasible]);
  }
  const qs=[...new Set(credible)].sort((a,b)=>a-b);if(qs.length!==credible.length)throw Error('Duplicated red mask');
  for(const z of qs){let x=z,r=0;for(let j=0;j<7;j++){if(x%5===4)r++;x=Math.floor(x/5)}sum[r]=(sum[r]??0)+1;}
  out.push({id:q.id,rare:q.rare,weight:q.weight,level:q.level,masks,credible:qs,prior:q.hi,prior_not_present:q.hi.filter(x=>!qs.includes(x))});
 }
 return {sum,charts:out};
}
function reducedPartnerRows(catalogue,levels,lower,weights){
 const rows=catalogue.trim().split(/\n/).map(s=>{const [id,f,n,w]=s.split(/\s+/);return{id:+id,f,n:+n,w}});
 function edges(n){const r=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)r.push([a,b]);return r}
 function idx(n,a,b){if(a>b)[a,b]=[b,a];return a*(2*n-1-a)/2+b-a-1}
 function perms(n){const r=[];function visit(p,m){if(p.length===n){r.push(p);return}for(let i=0;i<n;i++)if(!(m&1<<i))visit([...p,i],m|1<<i)}visit([],0);return r}
 const groups={};for(let n=3;n<=7;n++){const lookup=new Map,parents=n===3?new Map([['000',6000],['001',6001],['012',6002]]):new Map(rows.filter(t=>t.f==='K'&&t.n===n).map(t=>[t.w,t.id]));
   groups[n]={edges:edges(n),orders:perms(n),lookup,parents,bins:new Map(n<=4?lower[n]:levels[n+2].spokes)};
 }
 function canonical(sub,root){
  const n=sub.length,g=groups[n],initial=g.edges.map(([a,b])=>root[idx(7,sub[a],sub[b])]),k=initial.join('');
  if(g.lookup.has(k))return g.lookup.get(k);
  for(const p of g.orders){
   const v=g.edges.map(([a,b])=>initial[idx(n,p[a],p[b])]),h=[-1,-1,-1,-1];let nxt=0;
   const normalized=v.map(c=>{if(h[c]<0)h[c]=nxt++;return h[c]}).join('');
   if(!g.parents.has(normalized))continue;
   for(let c=0;c<4;c++)if(h[c]<0)h[c]=nxt++;
   const result={id:g.parents.get(normalized),sites:p,palette:h};g.lookup.set(k,result);return result;
  }throw Error('Unrepresented induced anchor '+sub+'/'+root);
 }
 const out=[],sum={};
 for(const q of weights.filter(q=>q.id!==5470)){
  const r=rows[q.id], oldNames=new Map,base=[...r.w].map(c=>+c===q.rare?3:(oldNames.has(c)?oldNames.get(c):((oldNames.set(c,oldNames.size)),oldNames.get(c))));
  const hb=[0,0,0,0,0];for(const c of base)hb[c]++;
  for(const high of q.hi){
   const first=Array.from({length:7},(_,j)=>Math.floor(high/5**j)%5), h0=hb.slice();for(const colour of first)h0[colour]++;
   const masks=[],credible=[];
   for(let mask=0;mask<128;mask++){
    const sub=Array.from({length:7},(_,j)=>j).filter(j=>!(mask&1<<j)),red=7-sub.length;
    if(h0[3]+h0[4]+red>6||[0,1,2].reduce((s,j)=>s+Math.max(0,10-h0[j]),0)>sub.length+1)continue;
    const chart=sub.length>=3?canonical(sub,base):{id:-1,sites:sub.map((_,j)=>j),palette:[0,1,2,3]};
    const spokes=sub.length>=3?(groups[sub.length].bins.get(chart.id)??[]):
      Array.from({length:4**sub.length},(_,j)=>[Array.from({length:sub.length},(_,k)=>Math.floor(j/4**k)%4).join('')]);
    let feasible=0;
    for(const [word] of spokes){
     const y=Array(7).fill(4);for(let j=0;j<sub.length;j++)y[sub[chart.sites[j]]]=chart.palette.indexOf(+word[j]);
     const h=h0.slice();for(const z of y)h[z]++;let choices=[];
     for(let c=0;c<5;c++)if([0,1,2].every(k=>h[k]+ +(c===k)>=10)&&h[3]+ +(c===3)>0&&h[4]+ +(c===4)>0)choices.push(c);
     if(!choices.length)continue;
     feasible++;const z=y.reduce((a,c,i)=>a+c*5**i,0);credible.push([z,choices]);
    }
    masks.push([mask,chart.id,sub.map((_,j)=>sub[chart.sites[j]]),chart.palette,spokes.length,feasible]);
   }
   credible.sort((a,b)=>a[0]-b[0]);
   out.push({id:q.id,rare:q.rare,high,masks,credible});
  }
 }
 return {sum,charts:out};
}
function reducedDoubleRows(catalogue,levels,lower,weights){
 const rows=catalogue.trim().split(/\n/).map(s=>{const [id,f,n,w]=s.split(/\s+/);return{id:+id,f,n:+n,w}});
 function edges(n){const r=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)r.push([a,b]);return r}
 function idx(n,a,b){if(a>b)[a,b]=[b,a];return a*(2*n-1-a)/2+b-a-1}
 function perms(n){const r=[];function visit(p,m){if(p.length===n){r.push(p);return}for(let i=0;i<n;i++)if(!(m&1<<i))visit([...p,i],m|1<<i)}visit([],0);return r}
 const groups={};for(let n=4;n<=7;n++){const lookup=new Map,parents=new Map(rows.filter(t=>t.f==='K'&&t.n===n).map(t=>[t.w,t.id]));
   groups[n]={edges:edges(n),orders:perms(n),lookup,parents,bins:new Map(n===4?lower[4]:levels[n+2].spokes)};
 }
 function canonical(sub,root){
  const n=sub.length,g=groups[n],initial=g.edges.map(([a,b])=>root[idx(6,sub[a],sub[b])]),k=initial.join('');
  if(g.lookup.has(k))return g.lookup.get(k);
  for(const p of g.orders){
   const v=g.edges.map(([a,b])=>initial[idx(n,p[a],p[b])]),h=[-1,-1,-1,-1];let nxt=0;
   const normalized=v.map(c=>{if(h[c]<0)h[c]=nxt++;return h[c]}).join('');
   if(!g.parents.has(normalized))continue;
   for(let c=0;c<4;c++)if(h[c]<0)h[c]=nxt++;
   const result={id:g.parents.get(normalized),sites:p,palette:h};g.lookup.set(k,result);return result;
  }throw Error('Unrepresented induced anchor '+sub+'/'+root);
 }
 const out=[];
 for(const r of rows.filter(r=>r.n===6&&r.f==='K'))for(let rare=0;rare<4;rare++){
  const ordinary=new Map,base=[...r.w].map(c=>+c===rare?3:(ordinary.has(c)?ordinary.get(c):(ordinary.set(c,ordinary.size),ordinary.get(c))));
  const hb=[0,0,0,0,0];for(const c of base)hb[c]++;
  if(hb[3]>1)continue;
  const occupied=new Set;for(const[a,b]of edges(6))if(base[idx(6,a,b)]===3){occupied.add(a);occupied.add(b);}
  const masks=[],credible=[];
  for(let red=0;red<6;red++){
   const sub=Array.from({length:6},(_,i)=>i).filter(i=>i!==red);
   const chart=canonical(sub,base),spokes=groups[5].bins.get(chart.id)??[];
   let feasible=0;
   for(const [s] of spokes){
    const row=Array(6).fill(4);for(let j=0;j<sub.length;j++)row[sub[chart.sites[j]]]=chart.palette.indexOf(+s[j]);
    const counts=[0,0,0,0,0];for(const c of row)counts[c]++;
    if(counts[3]>1||(!hb[3]&&counts[3]!==1)||occupied.has(row.indexOf(3))||[0,1,2].some(k=>hb[k]+counts[k]>10))continue;
    credible.push(row.reduce((a,c,i)=>a+c*5**i,0));feasible++;
   }
   masks.push([red,chart.id,sub.map((_,j)=>sub[chart.sites[j]]),chart.palette,spokes.length,feasible]);
  }
  out.push({id:r.id,rare,oldBlue:hb[3],masks,credible:credible.sort((a,b)=>a-b)});
 }
 return out;
}
function closeSharp(raw,levels,weights) {
 const rows=raw.trim().split(/\n/).map(s=>{const [id,flag,n,w]=s.split(/\s+/);return{id:+id,flag,n:+n,w}});
 const lower=lowerBins(raw);
 const bank=allSix(rows.filter(r=>r.flag==='K'&&r.n===6));
 function picker(n){
  function idx(order,a,b) {
    if(a>b) [a,b]=[b,a];
    return a*(2*order-1-a)/2+b-a-1;
  }
  function edges(order) {
    const all=[];
    for(let a=0;a<order;a++) for(let b=a+1;b<order;b++) all.push([a,b]);
    return all;
  }
  function placements(n,k) {
    const out=[];
    function visit(p,mask) {
      if(p.length===k) {out.push(p);return;}
      for(let i=0;i<n;i++) if(!(mask & 1<<i)) visit([...p,i],mask|1<<i);
    }
    visit([],0);
    return out;
  }
  function subsets(n,k){
    const result=[];
    for(let s=0;s<1<<n;s++){
      const sites=Array.from({length:n},(_,i)=>i).filter(i=>s&1<<i);
      if(sites.length===k) result.push(sites);
    }
    return result;
  }
  function normalize(w) {
    const map=new Map;
    const key=w.map(c=>{if(!map.has(c))map.set(c,map.size);return map.get(c)}).join('');
    return {key,ordered:[...map.keys()]};
  }
  function fillHues(h) {
    for(let i=0;i<4;i++) if(h.length<4&&!h.includes(i)) h.push(i);
    return h;
  }
  const rootByOrder={},permuted={},small={},subgraphs={};
  for(let k=4;k<=7;k++) {
    rootByOrder[k]=new Map(rows.filter(r=>r.flag==='F'&&r.n===k).map(r=>[r.w,r]));
    const e=edges(k);
    permuted[k]=placements(k,k).map(p=>[p,e.map(([a,b])=>idx(k,p[a],p[b]))]);
    subgraphs[k]=subsets(n,k).map(s=>[s,e.map(([a,b])=>idx(n,s[a],s[b]))]);
    if(k>5) continue;
    const tab=new Map;
    for(const [t,r] of rootByOrder[k]) for(const [p,ps] of permuted[k]) {
      const {key,ordered}=normalize(ps.map(i=>Number(t[i])));
      if(tab.has(key)) continue;
      const inv=p.map((_,i)=>p.indexOf(i));
      tab.set(key,[r.id,inv,ordered]);
    }
    small[k]=tab;
  }
  const cache=new Map;
  function obstruction(word) {
    for(let k=4;k<=7;k++) for(const [sites,slots] of subgraphs[k]){
      const raw=slots.map(i=>word[i]), {key,ordered}=normalize(raw);
      if(k<=5){
        const hit=small[k].get(key);
        if(hit){
          const [id,perm,hues]=hit;
          const map=[];
          for(let j=0;j<hues.length;j++) map[hues[j]]=ordered[j];
          return [id,perm.map(i=>sites[i]),fillHues(map)];
        }
      }else{
        const ckey=k+':'+key;
        if(!cache.has(ckey)){
          let witness=null;
          const norm=[...key].map(Number);
          for(const [p,ps] of permuted[k]){
            const view=normalize(ps.map(i=>norm[i]));
            const row=rootByOrder[k].get(view.key);
            if(row){witness=[row.id,p,view.ordered];break}
          }
          cache.set(ckey,witness);
        }
        const hit=cache.get(ckey);
        if(hit) return [hit[0],hit[1].map(i=>sites[i]),fillHues(hit[2].map(i=>ordered[i]))];
      }
    }
    return null;
  }

  return obstruction;
 }
 const smallFind={7:picker(7),8:picker(8),9:picker(9)};
 function certify(w,n){
  const first=obstruction(w,n,bank);if(!first)return null;
  const v=first.kind==='circles'?first:smallFind[n](w);
  if(!v)throw Error('No primitive geometric witness');
  if(Array.isArray(v)){
   const [id,s,h]=v,r=rows[id];
   if(s.length!==r.n||h.length!==4||new Set(s).size!==r.n||new Set(h).size!==4)throw Error('Bad site or palette injection');
   if(E[r.n].some(([i,j],k)=>w[index(n,s[i],s[j])]!==h[+r.w[k]]))throw Error('Bad source edge');
  }else{
   const [a,b]=v.centres,[c,d]=v.colours;
   if(new Set([a,b,...v.sites]).size!==5||v.sites.some(z=>w[index(n,a,z)]!==c||w[index(n,b,z)]!==d))throw Error('Bad circles');
  }
  return v;
 }
 function digits(w,n){return Array.from({length:n},(_,j)=>Math.floor(w/5**j)%5)}
 const highs=reducedHighRows(raw,levels,lower,weights).charts;
 const marked=[];
 for(const r of rows.filter(r=>r.flag==='K'&&r.n===7))for(let mark=0;mark<4;mark++){
  const d=Array(7).fill(0);let edge=0;
  E[7].forEach(([i,j],k)=>{if(+r.w[k]===mark){d[i]++;d[j]++;edge++}});
  if(edge<=5&&d.includes(0))marked.push([r.id,mark]);
 }
 const marks=new Set(highs.map(t=>t.id+'/'+t.rare));
 const missing=marked.filter(([id,c])=>!marks.has(id+'/'+c));
 if(JSON.stringify(missing)!=='[[5493,3]]')throw Error('Wrong marked orbit');
 const relabel=[1,0,4,5,2,3,6], reHue=[0,3,2,1],extra=rows[5493].w;
 if(E[7].some(([a,b],k)=>reHue[+extra[index(7,relabel[a],relabel[b])]]!==+extra[k])||!marks.has('5493/1'))throw Error('Spoke marking symmetry failed');
 const unary=[];
 for(const g of highs){
  const base=tag(rows[g.id],g.rare), block=Array(5).fill(0);for(const c of base)block[c]++;
  const required=Math.ceil((g.weight.reduce((s,w,k)=>s+w*(10-block[k]),0)-Math.max(...g.weight))/2);
  if(g.level!==required)throw Error('Incorrect weighted lower bound');
  for(let red=4;red<=7;red++)if(red+block[3]<=6&&(7-red)*Math.max(...g.weight)>=g.level)throw Error('Unjustified small colour-free face omission');
  const positive=[];for(const r of g.credible){const v=digits(r,7),w=E[8].map(([a,b])=>b===7?v[a]:base[index(7,a,b)]),e=certify(w,8);
   if(e)unary.push([g.id,g.rare,r,w.join(''),e]);else positive.push(r);}
  if(JSON.stringify(positive)!==JSON.stringify(g.prior))throw Error('High spoke count mismatch');
 }
 const partners=reducedPartnerRows(raw,levels,lower,weights).charts, finals=[];
 for(const g of partners){const base=tag(rows[g.id],g.rare),x=digits(g.high,7);for(const [yIndex,hues]of g.credible){
  const y=digits(yIndex,7);for(const c of hues){
   const w=E[9].map(([i,j])=>j<7?base[index(7,i,j)]:i===7?c:j===7?x[i]:y[i]),e=certify(w,9);
   if(!e)throw Error('Unexpected balanced nine-site word');finals.push([g.id,g.rare,g.high,yIndex,c,w.join(''),e]);}
 }}
 const doubles=reducedDoubleRows(raw,levels,lower),firsts=[],balanced=[],pairProofs=new Map;
 for(const g of doubles){const base=tag(rows[g.id],g.rare),hb=Array(5).fill(0);for(const a of base)hb[a]++;
  const positive=[];
  for(const code of g.credible){
   const v=digits(code,6),w=E[7].map(([i,j])=>j===6?v[i]:base[index(6,i,j)]),excluded=certify(w,7);
   if(excluded){firsts.push([g.id,g.rare,code,w.join(''),excluded]);continue}
   const h=Array(5).fill(0);for(const c of v)h[c]++;
   positive.push({code,v,h,red:v.indexOf(4),blue:v.indexOf(3)});
  }
  g.kept=positive.map(x=>x.code);
  for(let i=0;i<positive.length;i++)for(let j=i+1;j<positive.length;j++)for(let k=j+1;k<positive.length;k++){
   const t=[positive[i],positive[j],positive[k]], reds=t.map(y=>y.red), blues=t.map(y=>y.blue).filter(y=>y>=0);
   if(new Set(reds).size<3||new Set(blues).size<blues.length)continue;
   const deficits=[10,10,10,3,3].map((v,m)=>v-hb[m]-t.reduce((s,x)=>s+x.h[m],0));
   if(deficits.some(x=>x<0)||deficits[4]!==0)continue;
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){
    const tail=[a,b,c];if(deficits.some((v,h)=>tail.filter(x=>x===h).length!==v))continue;
    const pairs=[[0,1],[0,2],[1,2]],seen=new Set;let valid=true;
    pairs.forEach(([p,q],e)=>{if(tail[e]===3)for(const z of[p,q]){if(t[z].blue>=0||seen.has(z))valid=false;seen.add(z)}});
    if(!valid)continue;
    const choices=[];
    for(let n=0;n<3;n++){const [p,q]=pairs[n],colour=tail[n], key=[g.id,g.rare,t[p].code,t[q].code,colour].join('/');
     if(!pairProofs.has(key)){
      const full=E[8].map(([i,j])=>j<6?base[index(6,i,j)]:i<6?t[j===6?p:q].v[i]:colour);
      pairProofs.set(key,certify(full,8));
     }
     if(pairProofs.get(key))choices.push(key);
    }
    if(!choices.length)throw Error('No rejected pair in a balanced triangle');
    balanced.push([g.id,g.rare,...t.map(x=>x.code),...tail,choices]);
   }
  }
 }
 const cover=new Map;for(let i=0;i<balanced.length;i++)for(const key of balanced[i].at(-1)){const s=cover.get(key)??new Set;s.add(i);cover.set(key,s);}
 const pending=new Set(balanced.map((_,i)=>i)),order=[];
 while(pending.size){let count=0,winner=null;for(const [key,s]of cover){let score=0;for(const j of s)if(pending.has(j))score++;if(score>count){count=score;winner=key;}}
  if(!winner)throw Error('No cover');order.push(winner);for(const i of cover.get(winner))pending.delete(i);cover.delete(winner);}
 const selected=new Set(order);for(let i=order.length-1;i>=0;i--){const k=order[i];selected.delete(k);if(!balanced.every(b=>b.at(-1).some(k=>selected.has(k))))selected.add(k);}
 const coverRows=[...selected].map(k=>[...k.split('/').map(Number),pairProofs.get(k)]);
 const annotated=balanced.map(a=>[...a.slice(0,-1),a.at(-1).find(k=>selected.has(k))]);
 return {marked,mark_symmetry:{id:5493,sites:relabel,palette:reHue},high_masks:highs,high_obstructions:unary,
   partners,final_words:finals,double_roots:doubles,double_obstructions:firsts,double_balanced:annotated,double_pair_cover:coverRows};
}
const [models,levels,parameters,dest]=process.argv.slice(2);
const result=closeSharp(read(models,'896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e'),JSON.parse(read(levels,'5352ed624e19b9ece00300c092919dd3892dd72d671326090cb87659763522ad')),JSON.parse(read(parameters,'c3224fbee865cccccab448b525d793a00e514385a4c23b4d8c4e56a76e76ecb9')));
const serialized=JSON.stringify(result)+'\n';
if(digest(serialized)!=='310ad5b0532f39e570eec8fc8d996662fa3298647dd01e289cb9deb51af34e8c')throw Error('Result checksum mismatch');
writeFileSync(dest,serialized);
