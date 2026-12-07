import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
function physicalTerminals(catalogue, level) {
  const n=level.order,m=n-2;
  const rows=catalogue.trim().split(/\n/).map(s=>{
    const [id,flag,order,w]=s.split(/\s+/);
    return {id:Number(id),flag,n:Number(order),w};
  });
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
    throw Error('No primitive exclusion: '+word.join(''));
  }
  const positives=new Map(level.survivors.map(([i,a,b,c,id,p,h])=>[[i,a,b,c].join(':'),[id,p,h]]));
  const bins=new Map(level.spokes), cases=[], totals={}, primitive=new Set;
  const E=edges(n);
  for(const [rid,chart] of Object.entries(level.one_deletion.charts)){
    const old=rows[chart.anchor].w, x=chart.spoke;
    for(const [y] of bins.get(chart.anchor)) for(let hue=0;hue<4;hue++){
      const full=E.map(([i,j])=>j<m?Number(old[idx(m,i,j)]):i===m?hue:j===m?+x[i]:+y[i]);
      const normalizedPair=x<=y?[x,y]:[y,x];
      const p=positives.get([chart.anchor,...normalizedPair,hue].join(':'));
      let witness,kind;
      if(p&&rows[p[0]].flag==='K'){
        const s=p[1].map(v=>x<=y?v:v===m?m+1:v===m+1?m:v);
        const back=p[2].map((_,i)=>p[2].indexOf(i));
        witness=[p[0],s,back];
        kind='K';
      }else{
        witness=obstruction(full);
        kind='F';primitive.add(witness[0]);
      }
      const [id,sites,colours]=witness,r=rows[id];
      if(new Set(sites).size!==sites.length||new Set(colours).size!==4||
         edges(r.n).some(([a,b],j)=>full[idx(n,sites[a],sites[b])]!==colours[+r.w[j]]))
        throw Error('Invalid '+kind+' witness '+rid+'/'+x+'/'+y+'/'+hue+'/'+id);
      const key=kind+r.n;
      totals[key]=(totals[key]||0)+1;
      cases.push([+rid,y,hue,kind,...witness]);
    }
  }
  return {order:n,counts:totals,distinct_primitive_ids:[...primitive].sort((a,b)=>a-b),cases};
}
const [catalogue,input,destination]=process.argv.slice(2);
const raw=readFileSync(catalogue,'utf8'),rawLevels=readFileSync(input,'utf8');
if(digest(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') throw Error('Catalogue checksum mismatch');
if(digest(rawLevels)!=='5352ed624e19b9ece00300c092919dd3892dd72d671326090cb87659763522ad') throw Error('Amalgamation checksum mismatch');
const levels=JSON.parse(rawLevels), result={};
for(const n of [7,8,9,10]) result[n]=physicalTerminals(raw,levels[n]);
const out=JSON.stringify(result)+'\n';
if(digest(out)!=='95f77f1bc3099ebca6f42f05b544c52317407ecae69fc15330f4a2e511e854bc') throw Error('Direct witnesses checksum mismatch');
writeFileSync(destination,out);
