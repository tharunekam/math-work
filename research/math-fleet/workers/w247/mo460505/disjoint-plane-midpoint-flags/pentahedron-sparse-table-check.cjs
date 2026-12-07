'use strict';
const {tightRelations,reduceRelations,coordinateTables}=require('./pentahedron-tight-triples.cjs');

function makeHullChecker(z) {
 const n=z.n, pm=new Uint16Array(n),counts=new Uint8Array(15),stamp=new Uint32Array(n),pts=new Uint8Array(n);
 z.planes.forEach((H,i)=>H.forEach(x=>pm[x]|=1<<i));
 let tick=0;const base=z.op.map(row=>new Int16Array(row)), seeds=[], listed=new Set();
 function setTable(t) {for(const [a,b,c] of t.triples) {base[a][b]=base[b][a]=c;base[a][c]=base[c][a]=b;base[b][c]=base[c][b]=a;}}
 function hull(seed){
   ++tick;counts.fill(0);let len=0,common=32767,large=0;
   function push(x){if(stamp[x]===tick)return;stamp[x]=tick;pts[len++]=x;common&=pm[x];for(let u=pm[x];u;u&=u-1){const b=u&-u,h=31-Math.clz32(b);if(++counts[h]>=4)large|=b;}}
   seed.forEach(push);
   for(let j=0;j<len;j++){
    if(len>13||(large&~common))return true;
    for(let i=0;i<j;i++){const x=base[pts[i]][pts[j]];if(x>=0)push(x);}
   }
   return len>13||!!(large&~common);
 }
 function fail(){
   for(const s of seeds)if(hull(s))return s;
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const w=base[a][b];if(w<=b)continue;
    for(let c=0;c<n;c++)if(c!==a&&c!==b&&c!==w&&!(pm[a]&pm[b]&pm[c])){
     const s=[a,b,c];if(hull(s)){const k=a*n*n+b*n+c;if(!listed.has(k)&&seeds.length<240){seeds.push(s);listed.add(k);}return s;}
    }
   }
   return null;
 }
 return {setTable,fail,hull};
}

function prunePairDomains(z,opt,initialHosts) {
 const dom=opt.map(q=>q.map((_,i)=>i)),log=[];
 const limited=initialHosts;
 for(let round=0;round<4;round++){let changed=false;
  for(const h of limited)for(const j of limited)if(j!==h&&dom[h].length&&dom[j].length&&z.H[h].filter(x=>z.H[j].includes(x)).length===3){
   const chk=makeHullChecker(z),keep=[];
   for(const i of dom[h]){chk.setTable(opt[h][i]);let ok=false;for(const k of dom[j]){chk.setTable(opt[j][k]);if(!chk.fail()){ok=true;break;}}
     if(ok)keep.push(i);}
   if(keep.length<dom[h].length){log.push([h,j,dom[h].length,keep.length]);dom[h]=keep;changed=true;}
   if(!keep.length&&dom[h].length===0)return {dom,log,dead:true};
  }if(!changed)break;
 }
 return {dom,log,dead:false};
}
function tripleTrial(z,opt,dom,hosts){
 const chk=makeHullChecker(z),[a,b,c]=hosts,pass=[];
 for(const i of dom[a]){chk.setTable(opt[a][i]);for(const j of dom[b]){chk.setTable(opt[b][j]);for(const k of dom[c]){chk.setTable(opt[c][k]);if(!chk.fail())pass.push([i,j,k]);}}}
 return pass;
}

function squareCandidates(z,U,bodies,ref) {
 const R=tightRelations(z,U,ref);reduceRelations(R);
 const pairs=[[0,2],[0,6],[2,9],[6,9]].map(([a,b],i)=>{const r=R[i],x=r.vars.indexOf(a),y=r.vars.indexOf(b),m=new Map;
 for(const t of r.rows){if(!m.has(t[x]))m.set(t[x],new Set);m.get(t[x]).add(t[y]);}return m;});
 const tabs=[0,2,6,9].map(i=>coordinateTables(z,i,bodies)),check=makeHullChecker(z);let all=0;const live=[];
 for(const [a,bs] of pairs[0])for(const b of bs)for(const c of pairs[1].get(a)||[])for(const d of pairs[2].get(b)||[])if(pairs[3].get(c)?.has(d)){
  all++;const q=[a,b,c,d];q.forEach((v,i)=>check.setTable(tabs[i][v]));if(!check.fail())live.push(q);
 }
 return {all,live};
}
module.exports={makeHullChecker,prunePairDomains,tripleTrial,squareCandidates};
