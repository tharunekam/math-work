import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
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
const shapes={
  matching:[[0,1],[2,3],[4,5]],
  triangle:[[0,1],[0,2],[1,2],[3,4]]
};
function canonical(w,rareEdges) {
  const marks=new Set(rareEdges.map(([a,b])=>index(7,a,b)));
  let lowest, witness;
  for(const p of S7) {
    const cs=[];
    for(let j=0;j<21;j++) {
      const [a,b]=E[7][j], c=w[index(7,p[a],p[b])];
      if((c===3)!==marks.has(j))break;
      cs.push(c);
    }
    if(cs.length<21)continue;
    const key=normalized(cs,true);
    if(lowest===undefined||key<lowest){lowest=key; witness=p;}
  }
  return [lowest,witness];
}
function reconstructSeven(six,bank,sixOnly) {
  const output={};
  for(const [kind,shape] of Object.entries(shapes)) {
    const typ=graphType(6,shape), forms=new Map, accepted=[], roots=[];
    let examined=0;
    for(const s of six) for(let rare=0;rare<4;rare++) {
      const base=tag(s,rare);
      if(graphType(6,E[6].filter((_,i)=>base[i]===3))!==typ)continue;
      roots.push([s.id,rare]);
      for(let row=0;row<729;row++) {
        const w=E[7].map(([a,b])=>b===6?Math.floor(row/3**a)%3:base[index(6,a,b)]);
        examined++; if(obstruction(w,7,bank,!sixOnly))continue;
        const [key,p]=canonical(w,shape);
        if(key===undefined)throw Error('No seven-site relabelling');
        if(!forms.has(key))forms.set(key,{id:s.id,rare,row,permutation:p});
        accepted.push([s.id,rare,row,key]);
      }
    }
    output[kind]={roots,examined,accepted,forms:Object.fromEntries(forms)};
  }
  return output;
}
const marked=[[0,1],[0,2],[1,2],[3,4],[5,6],[7,8]];
// t,m count the first hue among the triangle and the three isolated edges.
// Zero/zero would mean that only one exceptional hue occurs. Swapping the two
// hues sends (t,m) to (3-t,3-m). Vertex permutations realize every ordering
// of the three triangle edges, and independently every ordering of the edges
// of the matching.
const chosen=[
  [0,1,[3,5],1,'triangle'], [0,2,[3,5],1,'triangle'], [0,3,[0,1],0,'matching'],
  [1,0,[0,1],1,'matching'], [1,1,[0,3],1,'matching'], [1,2,[2,7],0,'matching'],
  [1,3,[0,1],0,'matching']
];
function extensions(t,m,del,old,kind) {
  const rare=shapes[kind], ideal=new Set(rare.map(([a,b])=>index(7,a,b)));
  const R=Array.from({length:9},()=>Array(9).fill(9));
  for(let i=0;i<6;i++) {
    const [a,b]=marked[i], c=i<3?+(i>=t):+(i-3>=m);
    R[a][b]=R[b][a]=c===old?3:4;
  }
  const remaining=Array.from({length:9},(_,i)=>i).filter(i=>!del.includes(i)), sig=new Map;
  for(const p of S7) {
    const s=p.map(i=>remaining[i]);
    if(!E[7].every(([a,b],i)=>R[s[a]][s[b]]===(ideal.has(i)?3:9)))continue;
    let u=s.map(i=>R[i][del[0]]),v=s.map(i=>R[i][del[1]]);
    const last=R[del[0]][del[1]];
    if(u.join('')>v.join(''))[u,v]=[v,u];
    const k=u.join('')+'/'+v.join('')+'/'+last;
    if(!sig.has(k))sig.set(k,{u,v,last});
  }
  if(!sig.size)throw Error('Colour-class deletion or shape is wrong');
  return [...sig.values()];
}
function finish(bases,bank,sixOnly) {
  const charts=[], cases=[],terminals=[];
  for(const [t,m,del,old,kind] of chosen) {
    const patterns=extensions(t,m,del,old,kind);
    charts.push({t,m,del,old,kind,patterns});
    for(const key of Object.keys(bases[kind].forms)) {
      const base=[...key].map(Number),cache=new Map;
      function rows(mask) {
        const k=mask.join(''); if(cache.has(k))return cache.get(k);
        const count=mask.filter(c=>c===9).length,pass=[];
        for(let row=0;row<3**count;row++) {
          let j=0; const w=mask.map(c=>c!==9?c:Math.floor(row/3**j++)%3);
          if(!sixOnly&&[0,1,2].some(c=>base.filter(x=>x===c).length+w.filter(x=>x===c).length>10))continue;
          const all=E[8].map(([a,b])=>b===7?w[a]:base[index(7,a,b)]);
          if(!obstruction(all,8,bank,!sixOnly))pass.push([row,w]);
        }
        cache.set(k,pass); return pass;
      }
      if(sixOnly)for(const {u,v} of patterns) { rows(u); rows(v); }
      let candidates=0,balanced=0;
      for(const {u,v,last} of patterns) for(const [rx,x] of rows(u))for(const [ry,y] of rows(v))
        for(const c of last===9?[0,1,2]:[last]) {
          candidates++;
          const full=E[9].map(([a,b])=>b<=6?base[index(7,a,b)]:a===7?c:b===7?x[a]:y[a]);
          if([0,1,2].some(q=>full.filter(z=>z===q).length!==10))continue;
          balanced++;
          const witness=obstruction(full,9,bank);
          if(!witness)throw Error('Surviving nine-site completion');
          terminals.push({t,m,key,rx,ry,x,y,last:c,word:full.join(''),witness});
        }
      cases.push({t,m,key,candidates,balanced,rows:[...cache].map(([k,rs])=>[k,rs.map(r=>r[0])])});
    }
  }
  return {charts,cases,terminals};
}
export function solve(input,sixOnly=false) {
  const six=input.trim().split(/\r?\n/).map(line=>{
    const [id,tag,n,w]=line.split(' ');return {id:+id,tag,n:+n,w};
  }).filter(s=>s.n===6&&s.tag==='K');
  if(six.length!==111)throw Error('Missing six-site roots');
  const bank=allSix(six), bases=reconstructSeven(six,bank,sixOnly), output=finish(bases,bank,sixOnly);
  return {six_site_roots:six.length,orbit_keys:bank.size,bases,...output};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [catalogue, destination]=process.argv.slice(2);
  if(!catalogue||!destination)throw Error('usage: node exceptional_seven_route.mjs models.tsv output.json');
  const sha = s => createHash('sha256').update(s).digest('hex');
  const raw=fs.readFileSync(catalogue);
  if(sha(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('Catalogue digest mismatch');
  const payload=JSON.stringify(solve(raw.toString('utf8')))+'\n';
  if(sha(payload)!=='83870175b5dc995710ad410b9df2c9a951116ee836a35afdf4fe66d25e9727c3')throw Error('Witness transcript digest mismatch');
  fs.writeFileSync(destination,payload);
  console.log(sha(payload),destination);
}

export { E,S7,index,normalized,tag,allSix,obstruction };
