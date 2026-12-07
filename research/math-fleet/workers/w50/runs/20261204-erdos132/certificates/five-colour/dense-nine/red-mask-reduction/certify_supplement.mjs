import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {createHash} from 'node:crypto';
const digest=s=>createHash('sha256').update(s).digest('hex');
function read(p,h){const s=readFileSync(p,'utf8');if(digest(s)!==h)throw Error('Input mismatch '+p);return s;}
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
function chain(levels,lower){
 const bins={};for(const m of [3,4])bins[m]=new Map(lower[m]);for(const m of [5,6,7,8])bins[m]=new Map(levels[m+2].spokes);
 const needed={};for(let m=3;m<=8;m++)needed[m]=new Set(levels[m+2]?.one_deletion?.anchors??[]);
 const graph={};
 for(let m=8;m>=3;m--){
  const entries={};graph[m]=entries;
  if(m===3){for(const id of needed[m])entries[id]={id,probe:64,words:bins[m].get(id).map(x=>x[0])};continue}
  const byID=new Map;for(const [aid,b]of bins[m-1])for(const [sp,[rid,p,h]]of b)if(needed[m].has(rid)){
   const v=byID.get(rid)??[];v.push({anchor:aid,spoke:sp,sites:p,colours:h});byID.set(rid,v);
  }
  for(const id of [...needed[m]].sort((a,b)=>a-b)){
   const opts=byID.get(id);
   if(!opts?.length)throw Error('Uncovered predecessor '+m+':'+id);
   const score=v=>bins[m-1].get(v.anchor).length*4+(needed[m-1].has(v.anchor)?0:24);
   opts.sort((a,b)=>score(a)-score(b)||a.anchor-b.anchor||(a.spoke<b.spoke?-1:a.spoke>b.spoke?1:0));
   const pred=opts[0];needed[m-1].add(pred.anchor);entries[id]={id,predecessor:pred,
    probe:4*bins[m-1].get(pred.anchor).length,words:bins[m].get(id).map(x=>x[0])};
  }
 }
 return graph;
}
function chainEvidence(raw,graph){
 const rows=raw.trim().split(/\n/).map(s=>{const [id,flag,n,w]=s.split(/\s+/);return{id:+id,flag,n:+n,w}});
 rows[6000]={id:6000,flag:'K',n:3,w:'000'};rows[6001]={id:6001,flag:'K',n:3,w:'001'};rows[6002]={id:6002,flag:'K',n:3,w:'012'};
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
    rootByOrder[k]=new Map(rows.filter(r=>r&&r.flag==='F'&&r.n===k).map(r=>[r.w,r]));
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
 const kernels=new Map; function find(n,w){if(!kernels.has(n))kernels.set(n,picker(n));return kernels.get(n)(w);}
 function idx(n,a,b){if(a>b)[a,b]=[b,a];return a*(2*n-1-a)/2+b-a-1}
 const result={};
 for(const [m0,table]of Object.entries(graph)){
  const m=+m0,layer={};result[m]=layer;
  for(const [id0,rec]of Object.entries(table)){
   const id=+id0,model=rows[id], good=new Set(rec.words), actualGood=[], cases=[];
   const base=rec.predecessor,old=base?graph[m-1][base.anchor].words:Array.from({length:16},(_,i)=>String(i%4)+String(Math.floor(i/4)));
   for(const x of old)for(let c=0;c<4;c++){
    let z;if(base){z=Array(m);for(let j=0;j<m-1;j++)z[base.sites[j]]=base.colours.indexOf(+x[j]);z[base.sites[m-1]]=c;}else z=[+x[0],+x[1],c];
    const word=z.join('');if(good.has(word)){actualGood.push(word);cases.push([x,c,word]);continue;}
    const full=[];for(let i=0;i<=m;i++)for(let j=i+1;j<=m;j++)full.push(j===m?z[i]:+model.w[idx(m,i,j)]);
    const witness=find(m+1,full);if(!witness)throw Error('No excluded graph '+id+'/'+word);
    const [bad,sites,h]=witness,b=rows[bad];if(new Set(sites).size!==sites.length||new Set(h).size!==4)throw Error('Noninjective witness');
    let e=0;for(let a=0;a<b.n;a++)for(let j=a+1;j<b.n;j++)if(full[idx(m+1,sites[a],sites[j])]!==h[+b.w[e++]])throw Error('Incorrect witness edge');
    cases.push([x,c,word,...witness]);
   }
   if(cases.length!==rec.probe||actualGood.length!==good.size||new Set(actualGood).size!==good.size)throw Error('Nonexhaustive anchored input');
   layer[id]={...rec,rows:cases};
  }
 }
 return result;
}
function enlargeAnchors(raw,levels,lower,original,wanted){
 const bins={3:new Map(lower[3]),4:new Map(lower[4])};
 for(const m of [5,6,7,8])bins[m]=new Map(levels[m+2].spokes);
 const graph=JSON.parse(JSON.stringify(original)),needed={};
 for(let m=3;m<=8;m++)needed[m]=new Set(Object.keys(graph[m]).map(Number));
 for(const i of wanted)needed[Number(raw[i][2])].add(i);
 for(let m=8;m>=4;m--)for(const i of [...needed[m]].sort((a,b)=>a-b)){
  if(graph[m][i])continue;
  let choices=[];
  for(const [old,lists]of bins[m-1])for(const [s,[rid,p,h]] of lists)if(rid===i)
    choices.push({anchor:old,spoke:s,sites:p,colours:h});
  const score=x=>4*bins[m-1].get(x.anchor).length+(needed[m-1].has(x.anchor)?0:24);
  choices.sort((a,b)=>score(a)-score(b)||a.anchor-b.anchor||a.spoke.localeCompare(b.spoke));
  const chosen=choices[0];if(!chosen)throw Error('Missing lower canonical embedding for '+i);
  needed[m-1].add(chosen.anchor);
  graph[m][i]={id:i,predecessor:chosen,probe:4*bins[m-1].get(chosen.anchor).length,words:(bins[m].get(i)??[]).map(a=>a[0])};
 }
 return graph;
}
const [cat,coverage,sharp,manifest,out]=process.argv.slice(2);
const M=JSON.parse(read(manifest,'a0ce6e20292cfeede454918d117355e728567f9e0a0fd988dac990db30591679')),data=read(cat,M.inputs.catalogue),levels=JSON.parse(read(coverage,M.inputs.amalgamation)),record=JSON.parse(read(sharp,M.inputs.sharp));
const selected=new Set;for(const group of [...record.high_masks,...record.partners,...record.double_roots])for(const w of group.masks)selected.add(w[1]);
const lower=lowerBins(data),original=chain(levels,lower);
const all=enlargeAnchors(data.trim().split(/\n/).map(s=>s.split(' ')),levels,lower,original,[...selected].sort((a,b)=>a-b));
const verified=chainEvidence(data,all);let count=0,branches=0;
for(const p of M.pages){const block={};for(const id of p.ids){if(original[p.order][id])throw Error('Duplicate previous anchor');block[id]=verified[p.order][id];count++;branches+=block[id].rows.length;}
 const s=JSON.stringify(block)+'\n';if(digest(s)!==p.sha256||s.length!==p.bytes)throw Error('Result mismatch '+p.name);
 const dst=join(out,p.name);mkdirSync(dirname(dst),{recursive:true});writeFileSync(dst,s);}
if(count!==M.new_anchors||branches!==M.new_branches)throw Error('Incomplete supplement');
