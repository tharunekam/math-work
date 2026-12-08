// Usage: node verify-nine-cycle-anchors.mjs L5.json L6.json
// The two pinned JSON files are seven-distances/certificates/L{5,6}.json at
// alonamit1729/planar-distance-sets f60293a1805d5574a842e128c09d9d1d884dc78c.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import assert from "node:assert/strict";
function readBlob(path, expected) {
  const raw = readFileSync(path);
  const oid = createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
  assert.equal(oid,expected);
  return JSON.parse(raw);
}
function C9words(){
 const n=9,choices=Array.from({length:4},(_,i)=>[0,1,2,3].filter(j=>j!==i).concat(4));
 const out=new Map(), stats={words:0,backward:0,cap:0};
 const miss=Array(9).fill(0);
 function hue(x,y){let diff=(y-x+9)%9;if(diff>4)return hue(y,x);return choices[miss[x]][diff-1];}
 function encode(order){let s='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)s+=hue(order[i],order[j]);return s;}
 function proc(i){if(i<9){for(let v=0;v<4;v++){miss[i]=v;proc(i+1);}return;}
  stats.words++;
  for(let a=0;a<9;a++){let prev=-1;for(let k=1;k<=4;k++){const z=hue(a,(a-k+9)%9);if(z<=prev)return;prev=z;}}
  stats.backward++;
  let count=Array(5).fill(0);for(let a=0;a<9;a++)for(let j=a+1;j<9;j++)count[hue(a,j)]++;
  if(Math.max(...count)>13)return;stats.cap++;
  let canon='';for(let a=0;a<9;a++)for(const sign of [1,-1]){let key=encode(Array.from({length:9},(_,j)=>(a+sign*j+9)%9));if(!canon||key<canon)canon=key;}
  if(!out.has(canon))out.set(canon,{w:canon,c:count,miss:[...miss]});
 }
 proc(0);return {stats,rows:[...out.values()]};
}

function filterFacets(rows,table,n,cap){
 const vertexCount=table.n;
 function pair(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
 function perms(a){if(!a.length)return [[]];return a.flatMap((x,j)=>perms(a.filter((_,i)=>i!==j)).map(b=>[x,...b]));}
 function slots(n,v){let ix=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)ix.push(pair(n,v[i],v[j]));return ix;}
 const palette=cap+1;
 function code(w,ix){let id=0,used=0,lab=[-1,-1,-1,-1,-1,-1,-1,-1];for(const i of ix){const c=+w[i];if(lab[c]<0)lab[c]=used++;id=id*palette+lab[c];}return [id,used];}
 const orders=perms(Array.from({length:vertexCount},(_,i)=>i)).map(v=>slots(vertexCount,v));
 const known=new Set();for(const w of table.patterns){if(Math.max(...w)+1>cap)continue;for(const ix of orders)known.add(code(w,ix)[0]);}
 let facets=[];for(let m=0;m<1<<n;m++){let sites=[];for(let i=0;i<n;i++)if(m>>i&1)sites.push(i);if(sites.length===vertexCount)facets.push(slots(n,sites));}
 const kept=[];for(const r of rows){if(facets.every(ix=>{let [id,k]=code(r.w,ix);return k>cap||known.has(id);}))kept.push(r);}
 return kept;
}

function sevenAnchor(w) {
 function pair(i,j){return i*(17-i)/2+j-i-1;}
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
   const s=new Set();for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(i!==a&&i!==b&&j!==a&&j!==b)s.add(w[pair(i,j)]);
   if(s.size<=4)return [a,b];
 }
 return null;
}

function C9excluded(rows,table) {
  function pair(n,i,j){if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1;}
  function perms(xs){if(!xs.length)return [[]];return xs.flatMap((x,i)=>perms(xs.filter((_,j)=>i!==j)).map(v=>[x,...v]));}
  function slots(n,vs){let out=[]; for(let i=0;i<vs.length;i++)for(let j=i+1;j<vs.length;j++)out.push(pair(n,vs[i],vs[j]));return out;}
  const relabel=new Int8Array(5),ps=perms([0,1,2,3,4,5]).map(v=>slots(6,v));
  function code(w,ix){relabel.fill(-1);let next=0,h=0;for(const pos of ix){const c=w[pos];if(relabel[c]<0)relabel[c]=next++;h=5*h+relabel[c];}return h;}
  function toWord(k){let arr=[];for(let i=0;i<15;i++){arr.unshift(k%5);k=Math.floor(k/5);}return arr.join("");}
  const mem=new Map(),good=new Set();
  function canonical(w){const key=code(w,ps[0]);if(mem.has(key))return mem.get(key);
    let best=Infinity;const all=new Set();for(const ix of ps){const h=code(w,ix);all.add(h);if(h<best)best=h;}for(const h of all)mem.set(h,best);return best;}
  for(const w of table.patterns)if(Math.max(...w)<5)good.add(canonical(w));
  const sets=[];
  for(let mask=0;mask<512;mask++){const vs=[0,1,2,3,4,5,6,7,8].filter(i=>(mask>>i)&1);if(vs.length===6)sets.push([vs,slots(9,vs)]);}
  const targets=rows.map((row,idx)=>{let rs=[];for(const [vs,ix] of sets){let w=ix.map(i=>+row.w[i]);let c=canonical(w);if(!good.has(c))rs.push([toWord(c),vs]);}if(!rs.length)throw Error("No excluded facet");return rs;});
  const remaining=new Set(rows.map((_,i)=>i)), selected=[];
  while(remaining.size){
    const support=new Map();
    for(const i of remaining){for(const key of new Set(targets[i].map(x=>x[0]))){if(!support.has(key))support.set(key,[]);support.get(key).push(i);}}
    const [key,bucket]=[...support].sort((a,b)=>b[1].length-a[1].length||a[0].localeCompare(b[0]))[0];
    selected.push({word:key,uses:bucket.map(i=>({nine:rows[i].w,sites:targets[i].find(v=>v[0]===key)[1]}))});
    for(const i of bucket)remaining.delete(i);
  }
  return selected;
}
const five=readBlob(process.argv[2],"8ea77db1b88beeb8e667affba9e8405cbf9a7390");
const six=readBlob(process.argv[3],"f1f9493e2d76640b782bba91c7ecc6019d818ae4");
const {stats,rows}=C9words();
const eligible=filterFacets(rows,five,9,5);
const without=eligible.filter(row=>!sevenAnchor(row.w));
const excluded=C9excluded(without,six);
assert.deepEqual([stats.words,stats.backward,rows.length,eligible.length,without.length,excluded.length],
                 [262144,19684,1260,154,114,4]);
assert.deepEqual(excluded.map(x=>x.uses.length),[103,5,4,2]);
console.log(JSON.stringify({stats,dihedral_orbits:rows.length,five_facet_survivors:eligible.length,
  need_six_facets:without.length,excluded},null,2));
