'use strict';

// Standalone independent verification. Run "node verify.cjs" from a W67 checkout.
// Input catalogues retain their original Git object IDs in the older computations.
// The pair search propagates demands on degrees and forbidden link triangles.
// Direction rows are maximal independent sets in the ordinary vertex links.
// Final identification of oriented types tests every directed pair under a bijection.
const fs = require('node:fs');
const path = require('node:path');
const { gunzipSync } = require('node:zlib');
const assert = require('node:assert/strict');

function computations18(){
 const n=17,full=(1<<n)-1,bitCount=new Uint8Array(1<<18);
 for(let i=1;i<bitCount.length;++i)bitCount[i]=bitCount[i>>1]+(i&1);
 const first=x=>31-Math.clz32(x&-x);
 function unpack(raw,n,expected,classes){const length=n*(n-1)*(n-2)/6,bytes=Math.ceil(length/8);if(raw.length!==bytes*classes)throw Error('roster length');const result=[];for(let at=0;at<raw.length;at+=bytes){let w='',ones=0;for(let i=0;i<length;i++){let b=raw[at+(i>>3)]>>(i&7)&1;ones+=b;w+=b}if(ones!==expected)throw Error('edge count');result.push(w)}if(new Set(result).size!==classes)throw Error('duplicate');return result}
 function make(w,k){const all=(1<<k)-1,deg=new Int16Array(k),links=Array.from({length:k},()=>new Int32Array(k));let at=0;for(let a=0;a<k;a++)for(let b=a+1;b<k;b++)for(let c=b+1;c<k;c++){if(w[at++]==='0')continue;deg[a]++;deg[b]++;deg[c]++;links[a][b]|=1<<c;links[b][a]|=1<<c;links[a][c]|=1<<b;links[c][a]|=1<<b;links[b][c]|=1<<a;links[c][b]|=1<<a}
 if(at!==w.length)throw Error('word');for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){const mask=links[i][j];for(let m=mask;m;m&=m-1){let l=first(m);if(links[i][l]&links[j][l]&mask)throw Error('tetrahedron')}}return {k,all,w,deg,links}}
 function ext(w,emit){const H=make(w,n),need=Int16Array.from(H.deg,d=>81-d),possible=new Int32Array(n),yes=new Int32Array(n);for(let i=0;i<n;i++){if(need[i]<0||need[i]>11)return 0;for(let j=0;j<n;j++)if(i!==j){let c=bitCount[H.links[i][j]];if(c>11)return 0;if(c<11)possible[i]|=1<<j}}
 let nodes=0;
 function without(P,a,b){P[a]&=~(1<<b);P[b]&=~(1<<a)}
 function set(P,Y,D,a,b){if(!(P[a]&(1<<b)))return false;without(P,a,b);if(--D[a]<0||--D[b]<0)return false;Y[a]|=1<<b;Y[b]|=1<<a;
 let forbid=Y[a]&H.links[a][b];if(forbid&Y[b])return false;for(;forbid;forbid&=forbid-1)without(P,b,first(forbid));forbid=Y[b]&H.links[a][b];for(;forbid;forbid&=forbid-1)without(P,a,first(forbid));return true}
 function dfs(P,Y,D){nodes++;
 while(true){let stable=true;
 for(let i=0;i<n;i++){const m=P[i],sz=bitCount[m];if(D[i]<0||D[i]>sz)return;if(!m)continue;if(D[i]===0){for(let z=m;z;z&=z-1)without(P,i,first(z));stable=false}else if(D[i]===sz){for(let z=m;z;z&=z-1)if(!set(P,Y,D,i,first(z)))return;stable=false}}
 if(stable)break}
 let a=-1,score=Infinity;
 for(let i=0;i<n;i++)if(P[i]){let p=bitCount[P[i]],d=D[i];let s=Math.min(d,p-d)*32+p;if(s<score){score=s;a=i}}
 if(a<0){let out='',z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){for(let l=j+1;l<n;l++)out+=w[z++];out+=(Y[i]>>j)&1}emit(out);return}
 let b=-1,best=-1;for(let m=P[a];m;m&=m-1){const j=first(m);const gain=bitCount[(Y[j]&P[a]|Y[a]&P[j])&H.links[a][j]];if(gain>best){best=gain;b=j}}
 const Q=P.slice(),Z=Y.slice(),E=D.slice();if(set(Q,Z,E,a,b))dfs(Q,Z,E);without(P,a,b);dfs(P,Y,D)
 }
 dfs(possible,yes,need);return nodes
 }
 return {unpack,make,ext}
}

function patterns18(){
 const cc=computations18();const k=18,all=(1<<k)-1,pop=new Uint8Array(1<<k);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);const first=m=>31-Math.clz32(m&-m);
 function iso(a,b){const img=Array(k).fill(-1),order=[];function f(used){if(order.length===k)return true;let v=-1,m=0,z=Infinity;for(let i=0;i<k;i++)if(img[i]<0){let cand=0;for(let j=0;j<k;j++)if(!(used>>j&1)&&a.deg[i]===b.deg[j]){let ok=true;for(const u of order){if(pop[a.links[i][u]]!==pop[b.links[j][img[u]]]){ok=false;break}for(const t of order)if((a.links[i][u]>>t&1)!==(b.links[j][img[u]]>>img[t]&1)){ok=false;break}if(!ok)break}if(ok)cand|=1<<j}if(!cand)return false;if(pop[cand]<z){v=i;m=cand;z=pop[cand]}}
 order.push(v);for(;m;m&=m-1){const j=first(m);img[v]=j;if(f(used|1<<j))return true}img[v]=-1;order.pop();return false}return f(0)}
 function canonicalTypes(words){const reps=[];for(const w of words){const x=cc.make(w,k);if(!reps.some(h=>iso(x,h)))reps.push(x)}return reps}
 function sets(H){const options=[];for(let i=0;i<k;i++){const gs=Array.from({length:k},(_,j)=>all&~(1<<i|1<<j|H.links[i][j]));const res=[];function visit(P,X,U){if(!P){if(!X)res.push(U);return}let m=P&~gs[first(P|X)];while(m){const b=m&-m,j=first(b);visit(P&gs[j],X&gs[j],U|b);P^=b;X|=b;m^=b}}visit(all^(1<<i),0,0);res.sort((a,b)=>pop[b]-pop[a]||a-b);options.push(res)}return options}
 function arcSearch(options,target){const allowed=Array.from({length:k},(_,i)=>all^(1<<i)),rows=options.map(r=>r[0]);let nodes=0;
 function best(i){let winner=0;for(const s of options[i]){const m=s&allowed[i];if(pop[m]>pop[winner])winner=m}return winner}
 function f(){nodes++;let total=0;for(const s of rows)total+=pop[s];if(total<target)return false;let a=-1,b=-1;for(let i=0;i<k&&a<0;i++)for(let m=rows[i]&~((2<<i)-1);m;m&=m-1){const j=first(m);if(rows[j]>>i&1){a=i;b=j;break}}
 if(a<0)return true;for(const [i,j] of [[a,b],[b,a]]){const s=rows[i];allowed[i]^=1<<j;rows[i]=best(i);if(f())return true;rows[i]=s;allowed[i]^=1<<j}return false}const yes=f();return {yes,nodes}}
 function topRows(options,emit){const rows=Array(k).fill(0),eligible=options.map(v=>v.filter(s=>pop[s]===6));if(options.some(r=>pop[r[0]]!==6))throw Error('maximum row size differs');function dfs(rest,opts){if(!rest){emit(rows.slice());return}let i=-1,size=Infinity;for(let m=rest;m;m&=m-1){const a=first(m);if(opts[a].length<size){size=opts[a].length;i=a}}const next=rest^(1<<i);for(const r of opts[i]){const o=opts.slice();let good=true;for(let z=next&r;z;z&=z-1){const j=first(z);o[j]=o[j].filter(s=>!(s>>i&1));if(!o[j].length){good=false;break}}if(good){rows[i]=r;dfs(next,o)}}}dfs(all,eligible)}
 function geometry(H,rows,sharp=true){const incoming=new Int32Array(k),groups=[];for(let i=0;i<k;i++)for(let m=rows[i];m;m&=m-1)incoming[first(m)]|=1<<i;const balanced=!incoming.some(s=>pop[s]!==6);if(sharp&&!balanced)throw Error('unbalanced sharp orientation');
 const blank=rows.map((r,i)=>all^(r|incoming[i]|1<<i));let seen=0;
 for(let i=0;i<k;i++)if(!(seen>>i&1)){let m=1<<i,c=m;while(m){let more=0;for(let z=m;z;z&=z-1)more|=blank[first(z)];m=more&~c;c|=m}groups.push(c);seen|=c}
 const blocks=groups.map(m=>pop[m]).sort((a,b)=>a-b).join('/');let cycles=0,outside=0,missing=0;
 for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)for(let l=j+1;l<k;l++){
 const t=1<<i|1<<j|1<<l;const edges=[i,j,l].map(v=>pop[rows[v]&t]);const dirs=[i,j,l].map(v=>pop[(rows[v]|incoming[v])&t]);const admissible=!edges.includes(2)&&!dirs.includes(0),yes=Boolean(H.links[i][j]&(1<<l));if(yes&&!admissible)outside++;if(!yes&&admissible)missing++}
 for(let a=0;a<k;a++)for(let b=a+1;b<k;b++)if(blank[a]>>b&1){const f=rows[a]&incoming[b],g=rows[b]&incoming[a];for(let s=f;s;s&=s-1)cycles+=pop[blank[first(s)]&g]}
 if(sharp)return {blocks,cycles:cycles/2,outside,missing};
 const complete=groups.every(g=>{for(let m=g;m;m&=m-1){const v=first(m);if((blank[v]|1<<v)!==g)return false}return true});
 return {blocks,complete,balanced,cycles:cycles/2,outside,missing}}
 return {canonicalTypes,sets,arcSearch,topRows,geometry}
}

function directedQuotient(orientations){const n=18,full=(1<<n)-1,pop=new Uint8Array(1<<n);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>1]+(i&1);const fst=x=>31-Math.clz32(x&-x);
 function graph(entry){const rows=entry.slice(1),incoming=rows.map((_,j)=>rows.reduce((s,r,i)=>s|((r>>j&1)<<i),0)),G=rows.map((r,i)=>full^(r|incoming[i]|1<<i));let blocks=[];for(let i=0;i<n;i++){let mask=G[i]|1<<i;if(!blocks.includes(mask))blocks.push(mask)}if(blocks.length!==3)throw Error('blocks');const initial=rows.map(r=>blocks.map(b=>pop[r&b]).sort().join('/'));let col=initial;
 for(let t=0;t<4;t++){const dict=[...new Set(col)].sort(),cells=dict.map(k=>col.reduce((m,s,i)=>s===k?m|1<<i:m,0));const next=rows.map((r,i)=>dict.indexOf(col[i])+':'+cells.map(c=>pop[r&c]+'/'+pop[incoming[i]&c]).join(','));if(new Set(next).size===dict.length){col=next;break}col=next}
 return {rows,incoming,col,id:entry[0],fp:JSON.stringify(col.slice().sort())}}
 function iso(A,B){let img=Array(n).fill(-1),used=0,order=[];function visit(){if(order.length===n)return true;let v=-1,mask=0,min=Infinity;for(let i=0;i<n;i++)if(img[i]<0){let m=0;for(let j=0;j<n;j++)if(!(used>>j&1)&&A.col[i]===B.col[j]){let ok=true;for(const x of order){if((A.rows[i]>>x&1)!==(B.rows[j]>>img[x]&1)||(A.rows[x]>>i&1)!==(B.rows[img[x]]>>j&1)){ok=false;break}}if(ok)m|=1<<j}if(!m)return false;if(pop[m]<min){v=i;mask=m;min=pop[m]}}order.push(v);for(let m=mask;m;m&=m-1){const j=fst(m);img[v]=j;used^=1<<j;if(visit())return true;used^=1<<j}img[v]=-1;order.pop();return false}return visit()}
 const pools=new Map(),reps=[],ids=[];for(const r of orientations){const a=graph(r);const key=a.id+'|'+a.fp;if(!pools.has(key))pools.set(key,[]);let hit=pools.get(key).find(o=>iso(a,o.a));if(!hit){hit={a,id:reps.length};reps.push(r);pools.get(key).push(hit)}ids.push(hit.id)}return {reps,ids}}

module.exports = {computations18, patterns18, directedQuotient};

function main() {
const c = computations18();
const p = patterns18();
function readCatalogue(relative, vertices, edges, classes) {
  const data = gunzipSync(fs.readFileSync(path.join(__dirname, relative)));
  return c.unpack(data, vertices, edges, classes);
}
const parents = readCatalogue('../../seventeen/extremal-arcs/markstrom-405.gz', 17, 405, 2028);
const near = readCatalogue('../../nineteen/known-484-components/inputs/catalog485.gz', 18, 485, 823);
const labels = [];
let visited = 0;
let positiveParents = 0;
for (const word of parents) {
  const before = labels.length;
  visited += c.ext(word, extension => {
    c.make(extension, 18);
    labels.push(extension);
  });
  if (labels.length > before) positiveParents++;
}
assert.equal(visited, 751324);
assert.equal(labels.length, 48);
assert.equal(positiveParents, 48);
const types = p.canonicalTypes(labels);
assert.equal(types.length, 16);
const orientations = [];
const byType = [];
for (const [id, model] of types.entries()) {
  const options = p.sets(model);
  assert.equal(p.arcSearch(options, 109).yes, false);
  const before = orientations.length;
  p.topRows(options, rows => {
    const result = p.geometry(model, rows);
    assert.deepEqual(result, {blocks:'6/6/6', cycles:0, outside:0, missing:0});
    orientations.push([id, ...rows]);
  });
  byType.push(orientations.length - before);
}
assert.equal(orientations.length, 657);
const quotient = directedQuotient(orientations);
assert.equal(quotient.reps.length, 32);
for (let i = 0; i < types.length; i++)
  assert.equal(quotient.reps.filter(row => row[0] === i).length, 2);

const arcCounts = {107:0, 108:0, 109:0};
for (const word of near) {
  const model = c.make(word, 18);
  const options = p.sets(model);
  for (const a of [107, 108, 109]) if (p.arcSearch(options, a).yes) arcCounts[a]++;
}
assert.deepEqual(arcCounts, {107:823, 108:780, 109:0});
console.log(JSON.stringify({
  parents: parents.length, visited, positiveParents, labelledExtensions:labels.length,
  ordinaryTypes:types.length, sharpAssignments:orientations.length,
  orientedTypes:quotient.reps.length, assignmentsByModel:byType, nearArcThresholds:arcCounts
}, null, 2));
}

if (require.main === module) main();
