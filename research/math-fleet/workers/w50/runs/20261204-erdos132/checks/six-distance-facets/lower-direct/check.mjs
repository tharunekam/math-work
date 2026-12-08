// Replay all signed exclusions and surviving chart embeddings at 4, 5, and 6 sites.
// node lower-direct/check.mjs <six-distance-facets-directory> [output-directory]
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";
const dir=process.argv[2];
const read=name=>readFileSync(join(dir,name),"utf8");
const json=name=>JSON.parse(read(name));
const produce=(function(ctx) {
const {four,stages,lifts,sources}=ctx;
const range=n=>Array.from({length:n},(_,i)=>i), idx=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1};
const pairs=n=>range(n).flatMap(i=>range(n).slice(i+1).map(j=>[i,j]));
const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[v,...t])):[[]];
const norm=arr=>{let from=[-1,-1,-1,-1],to=[],k=0;for(const c of arr){if(from[c]===-1){from[c]=to.length;to.push(c)}k=k*4+from[c]}return[k,to,from]};
const subs=(n,m)=>{let out=[];function go(a,s){if(a.length===m){out.push(a);return}for(let i=s;i<n;i++)go([...a,i],i+1)}go([],0);return out};
const pack=xs=>xs.reduceRight((v,x)=>16*v+x,0),unpack=(v,n)=>range(n).map(i=>Math.floor(v/16**i)%16);
const edgePairs=Array.from({length:7},(_,i)=>pairs(i));const sourceIndex=new Map(sources.map((w,i)=>[w,i]));
const dict=Array.from({length:6},()=>new Map());
for(const [n,ws] of [[4,['000000']],[5,stages[0].targets.slice(stages[0].positive_targets)]]){
 for(const w of ws){const id=sourceIndex.get(w);if(id===undefined)throw Error(w);
   for(const perm of perms(range(n))){const inv=Array(n);perm.forEach((p,i)=>inv[p]=i);
     const [key,,from]=norm(edgePairs[n].map(([i,j])=>+w[idx(n,inv[i],inv[j])]));
     if(!dict[n].has(key))dict[n].set(key,[id,perm,from.slice(0,1+Math.max(...w.split('').map(Number)))]);
   }
 }
}
let rows=[],counts=[],sourcesUsed=new Map();
function verify(input,n,w,s,k){
 const m=range(9).find(i=>i*(i-1)/2===w.length);const p=unpack(s,m),h=unpack(k,1+Math.max(...w.split('').map(Number)));
 if(new Set(p).size!==m||new Set(h).size!==h.length||p.some(v=>v>=n)||h.some(c=>c>=4))throw Error('invalid maps');
 for(let t=0;t<w.length;t++){const [i,j]=edgePairs[m][t];if(input[idx(n,p[i],p[j])]!==h[+w[t]])throw Error('bad edge '+[n,w,s,k,t,input].join('/'))}
}
function grow(base,n,raw){let out=[];for(const [i,j] of edgePairs[n+1])out.push(j===n?Math.floor(raw/4**i)%4:+base[idx(n,i,j)]);return out}
for(let stage=0;stage<3;stage++){
 const n=stage+4,meta=stage?stages[stage-1]:four,base=stage?meta.roots.map(x=>x.base):[''],permaps=stage?lifts[stage-1].trim().split('\n').map(line=>line.split(' ')):null;
 let historic=new Map();if(permaps)for(const [r,raw,z,p,h] of permaps)historic.set(+r*4**(n-1)+(+raw),[+z,parseInt(p,36),parseInt(h,36)]);
 const count={order:n,raw:0,positive:0,signed:{},hereditary:0,recovered:0};
 const windows=[4,5].filter(m=>m<n).map(m=>[m,subs(n,m).map(sites=>[sites,edgePairs[m].map(([i,j])=>idx(n,sites[i],sites[j]))])]);
 const ref=stage?meta.positive_targets:meta.targets.length-1;
 for(let r=0;r<base.length;r++){let rs=[];const max=stage?4**(n-1):4096;
    for(let raw=0;raw<max;raw++){
      let word=stage?grow(base[r],n-1,raw):range(6).map(i=>Math.floor(raw/4**i)%4),e;
      if(!stage){let rawRecord=BigInt(parseInt(meta.records[raw],36));e=[Number(rawRecord%32n),Number((rawRecord>>5n)%65536n),Number(rawRecord>>21n)]}
      else e=historic.get(r*4**(n-1)+raw);
      let z,sc,hc,w,keep;
      if(e){count.hereditary++;let dest=e[0];[sc,hc]=e.slice(1);w=meta.targets[dest];keep=dest<ref;z=keep?dest:sourceIndex.get(w);if(z===undefined)throw Error(w)}
      else{let found=false;for(const [m,ws] of windows){for(const [ss,ps] of ws){const [key,to]=norm(ps.map(i=>word[i]));const entry=dict[m].get(key);if(entry){const [id,perm,from]=entry;z=id;sc=pack(perm.map(i=>ss[i]));hc=pack(from.map(x=>to[x]));w=sources[z];keep=false;found=true;break}}if(found)break}
        if(!found)throw Error('missing '+[n,r,raw,word].join('/'));count.recovered++;}
      verify(word,n,w,sc,hc);count.raw++;
      if(keep)count.positive++;else{let m=range(9).find(i=>i*(i-1)/2===w.length);count.signed[m]=(count.signed[m]??0)+1;sourcesUsed.set(z,(sourcesUsed.get(z)??0)+1)}
      rs.push([keep?z:-1-z,sc,hc].map(x=>x.toString(36)).join('/'));
    }
    rows.push([n,r,rs]);
 }
 counts.push(count);
}
return{rows,counts,distinctSources:sourcesUsed.size,distinctByOrder:[4,5,6].map(n=>[n,[...sourcesUsed.keys()].filter(i=>sources[i].length===n*(n-1)/2).length])};
});
const out=produce({four:json("lower-star-lifts/four-site-orbits.json")["4"],stages:["4-4","5-4"].map(s=>json("lower-star-lifts/stage-"+s+".json")),lifts:["4-4","5-4"].map(s=>read("lower-star-lifts/stage-"+s+".lifts")),sources:read("six-pin-pair-direct/sources.txt").trim().split(/\r?\n/)});
const fingerprint=[];
for(const n of [4,5,6]){
  const rows=out.rows.filter(t=>t[0]===n);let page=0;
  for(let start=0;start<rows.length;start+=24){
    const body=rows.slice(start,start+24).flatMap(([,root,lifts])=>["#"+root,lifts.join("\n")]).join("\n")+"\n";
    const name="roots-"+n+"-"+String(page++).padStart(2,"0")+".pack";
    if(process.argv[3]){mkdirSync(process.argv[3],{recursive:true});writeFileSync(join(process.argv[3],name),body);}
    else if(read("lower-direct/"+name)!==body)throw Error("direct orbit packet differs: "+name);
    fingerprint.push([name,body.length]);
  }
}
console.log(JSON.stringify({counts:out.counts,distinctSignedSources:out.distinctSources,distinctByOrder:out.distinctByOrder,pages:fingerprint},null,2));
