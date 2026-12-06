import assert from 'node:assert/strict';
import fs from 'node:fs';
const data=JSON.parse(fs.readFileSync(new URL('vega16-support-certificates.json',import.meta.url)));
const ALL=(1<<16)-1;
const vertices=(m)=>Array.from({length:16},(_,i)=>i).filter(i=>m>>i&1);
const bitCount=(m)=>vertices(m).length;
function graphs(k){const q=3*k-1,n=q+8,rows=Array(n).fill(0);function add(i,j){if(i>=j)throw Error('unordered');rows[i]|=1<<j;rows[j]|=1<<i;}for(let i=0;i<q;i++){for(let j=i+1;j<q;j++)if(k<=j-i&&j-i<=2*k-1)add(i,j);const C=i<k?[0,3]:i<2*k?[1,4]:[2,5];for(const t of C)add(i,q+t);}for(const [a,b] of [[0,1],[1,2],[2,3],[3,4],[4,5],[0,5],[0,6],[2,6],[4,6],[6,7],[1,7],[3,7],[5,7]])add(q+a,q+b);return rows}
function findHom(src,trg,active,automorphisms){const values=m=>{const a=[];for(;m;m&=m-1)a.push(31-Math.clz32(m&-m));return a};const S=values(active),N=src.map(r=>values(r&active)),all=(1<<trg.length)-1;const unions=Array(1<<trg.length).fill(0);for(let u=1;u<=all;u++){const l=u&-u;unions[u]=unions[u^l]|trg[31-Math.clz32(l)];}const pop=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0F0F0F0F)*0x01010101)>>>24};let calls=0;function dfs(D,first){calls++;let best=null,score=-1;for(const i of S){let h=pop(D[i]);if(!h)return null;if(h===1)continue;let v=1000*(16-h)+N[i].length;if(v>score){best=i;score=v;}}if(best===null){return D.map((d,i)=>active>>i&1?31-Math.clz32(d):-1);}let allowed=D[best];if(first&&automorphisms){for(const j of values(allowed))if(automorphisms.some(g=>g[j]<j))allowed&=~(1<<j);}for(const a of values(allowed)){const P=D.slice();P[best]=1<<a;const Q=[best];let bad=false;for(let p=0;p<Q.length&&!bad;p++){const i=Q[p],u=unions[P[i]];for(const j of N[i]){const v=P[j]&u;if(!v){bad=true;break}if(v!==P[j]){P[j]=v;Q.push(j)}}}if(!bad){const res=dfs(P,false);if(res)return res;}}return null;}const map=dfs(src.map(()=>all),true);return {map,calls}}
const original=graphs(3),host=graphs(2);
assert.deepEqual(original,data.source_rows);
assert.deepEqual(host,data.host_Vega13_rows);
const F4=Array.from({length:11},(_,i)=>Array.from({length:11},(_,j)=>j)
  .filter(j=>4<=Math.abs(i-j)&&Math.abs(i-j)<=7).reduce((m,j)=>m|(1<<j),0));
const deleted=original.slice(0,14).map(r=>r&16383);
function validateMaps(packet,target){
  return Object.entries(packet).map(([key,image])=>{
    const support=Number(key),S=vertices(support);
    assert.equal(image.length,16);
    for(const i of S){
      assert(Number.isInteger(image[i])&&image[i]>=0&&image[i]<target.length);
      for(const j of S)if(original[i]>>j&1)assert(target[image[i]]>>image[j]&1);
    }
    return support;
  });
}
const hosts=[validateMaps(data.maps_to_Vega13,host),validateMaps(data.maps_to_Andrasfai_F4,F4),
             validateMaps(data.maps_to_Vega3_without_xy,deleted)];
assert.deepEqual(hosts.map(xs=>xs.length),[30,10,1]);
for(const core of data.minimal_non_Vega13){
  assert.equal(bitCount(core),11);
  assert.equal(findHom(original,host,core,null).map,null);
}
const category=new Uint8Array(65536),totals=[0,0,0,0];
for(let m=0;m<=ALL;m++){
  const bucket=hosts.findIndex(xs=>xs.some(k=>(m&k)===m));
  category[m]=bucket<0?3:bucket;totals[category[m]]++;
  assert.equal(category[m]!==0,data.minimal_non_Vega13.some(k=>(m&k)===k));
}
assert.deepEqual(totals,[65268,152,8,108]);
assert.deepEqual(Array.from({length:65536},(_,m)=>m).filter(m=>category[m]===3),data.uncovered_after_three_hosts);
const sizes=new Uint8Array(65536),edge=new Uint8Array(65536),maxDeg=new Uint8Array(65536);
const sharp=[];
for(let m=1;m<=ALL;m++){
  const a=m&-m,i=31-Math.clz32(a);sizes[m]=sizes[m^a]+1;edge[m]=edge[m^a]+sizes[original[i]&(m^a)];
  const cells=new Map();
  for(const u of vertices(m)){
    const n=original[u]&m;maxDeg[m]=Math.max(maxDeg[m],sizes[n]);
    cells.set(n,(cells.get(n)||0)|(1<<u));
  }
  if(cells.size===5&&[...cells].every(([n,C])=>!(n&C)&&[...cells.values()].filter(K=>(n&K)===K).length===2)){
    sharp.push(m);assert.equal(category[m],0);
  }
}
assert.equal(sharp.length,1311);
assert.equal(sharp.filter(m=>!sharp.some(k=>m!==k&&(m&k)===m)).length,103);
const records=new Map(data.uniform_residual_halves.map(row=>[row[0],row]));
assert.equal(records.size,268);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const spectrum={};let sharpUniform=0,maxResidual=0;
for(let n=1;n<=16;n++){
  const K=Math.ceil(n/2),cost=new Uint16Array(65536);cost.fill(65535);
  for(let m=1;m<=ALL;m++){
    if(sizes[m]===K){cost[m]=2*edge[m]-(n%2?maxDeg[m]:0);}
    else if(K<sizes[m]&&sizes[m]<=n){
      for(let q=m;q;q&=q-1)cost[m]=Math.min(cost[m],cost[m^(q&-q)]);
    }
  }
  for(let m=1;m<=ALL;m++)if(sizes[m]===n){
    const num=cost[m],den=2*n*n,d=gcd(num,den),k=(num/d)+'/'+(den/d);
    spectrum[k]=(spectrum[k]||0)+1;
    assert(50*num<=den);
    if(50*num===den){sharpUniform++;assert.equal(n,5);assert(sharp.includes(m));}
    if(category[m]){
      const [s,a,b,T,j]=records.get(m);
      assert.equal(s,m);assert.equal(a,num);assert.equal(b,den);
      assert.equal(T&m,T);assert.equal(sizes[T],K);
      if(n%2){assert(T>>j&1);assert.equal(2*edge[T]-sizes[original[j]&T],num);}
      else{assert.equal(j,-1);assert.equal(2*edge[T],num);}
      assert(121*num<=2*den);if(121*num===2*den)maxResidual++;
    }
  }
}
assert.deepEqual(spectrum,data.uniform_spectrum);
assert.equal(sharpUniform,158);assert.equal(maxResidual,6);
console.log(JSON.stringify({supportClasses:totals,sharpCyclic:sharp.length,uniformSharp:sharpUniform,
  uniformResidualMaximum:'2/121',uniformResidualMaximizers:maxResidual}));
