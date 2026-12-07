'use strict';
const assert = require('node:assert/strict');
const {models} = require('./pasch-cone-fillings.cjs');

function localData(model) {
  const maxima = Array(14).fill(-Infinity);
  for (let mask = 0; mask < 8192; mask++) {
    const points = Array.from({length:13}, (_, i) => i).filter(i => mask & (1 << i));
    const lines = model.lines.filter(line => line.every(i => mask & (1 << i)));
    const energy = points.reduce((sum, p) => sum + lines.filter(line => line.includes(p)).length ** 2, 0) - points.length * lines.length;
    maxima[points.length] = Math.max(maxima[points.length], energy);
    if (points.length === 10 && energy > 0) {
      assert.equal(lines.length, 11);
      assert.equal(energy, 1);
    }
  }
  // An edge in any cubic pencil belongs to at most one triangle there.
  for (const line of model.lines) for (let x = 0; x < 13; x++) {
    if (line.includes(x)) continue;
    for (const a of line) {
      const y = model.op[x][a];
      const common = line.map(b => model.op[x][b]).filter(z => z !== y && line.includes(model.op[y][z]));
      assert.ok(common.length <= 1);
    }
  }
  assert.deepEqual(maxima, [0,0,0,0,0,0,0,0,-2,-2,1,20,60,130]);
  return maxima;
}

// Canonical colored incidence graphs retain the point and marked-line classes.
function canonical(adj,lines){const k=adj.length,graph=adj.slice(),colors=Array.from({length:k},()=>0);for(const L of lines){const node=graph.length;graph.push(0);colors.push(1);for(const v of L){graph[v]|=1<<node;graph[node]|=1<<v;}}
 function refine(c){while(true){let sig=c.map((t,i)=>t+'|'+c.filter((_,j)=>graph[i]&1<<j).sort((a,b)=>a-b).join(',')),keys=[...new Set(sig)].sort(),q=sig.map(s=>keys.indexOf(s));if(new Set(c).size===keys.length)return q;c=q;}}
 function key(c){c=refine(c);if(new Set(c).size===c.length){const vs=c.map((t,i)=>[t,i]).sort((a,b)=>a[0]-b[0]).map(a=>a[1]);return vs.map(i=>i<k?'p':'l').join('')+':'+vs.map(i=>vs.map(j=>graph[i]&1<<j?'1':'0').join('')).join('/');}
 let cl=[...new Set(c)].map(t=>c.map((x,i)=>[x,i]).filter(x=>x[0]===t).map(x=>x[1])).filter(v=>v.length>1).sort((a,b)=>a.length-b.length)[0],best='z';for(const v of cl){const d=c.slice();d[v]=Math.max(...c)+1;const x=key(d);if(x<best)best=x;}return best;}
 return key(colors);}

// Build up to four physical exterior triples, then fill remaining nonedges.
// Vertices appear in increasing order of first use; all other edges are considered.
function exteriorTables(q,allowedEdges,centermin,options={}){
 const pop=m=>m.toString(2).replace(/0/g,'').length;
 const V=Array.from({length:q},(_,i)=>i),all=(1<<q)-1,B2=V.flatMap(i=>V.filter(j=>j<i).map(j=>[j,i]));
 const sets6=[],sets5=[];for(let s=0;s<=all;s++){let n=pop(s);if(n===6)sets6.push(s);if(n===5)sets5.push(s);}
 const ylines=[],rd=Array(q).fill(0),adj=Array(q).fill(0);
 const degMax=q-1-centermin,ms=allowedEdges.map(e=>q*(q-1)/2-e);
 let count=0,passed=0,examples=[],table={};
 function ok(){
 for(const s of sets5)if(V.every(i=>!(s&1<<i)||!(adj[i]&s)))return false;
 for(const s of sets6){let end=0,mat=true;for(const i of V)if(s&1<<i){let d=adj[i]&s;if(d&(d-1)){mat=false;break;}if(d)end++;}if(!mat)continue;
 if(end<6)return false;for(const x of V)if(!(s&1<<x)){const n=adj[x]&s;for(const v of V)if(s&1<<v){if(!(n&~((1<<v)|(adj[v]&s))))return false;}}}
 const rmax=options.colorMax??99,exp=options.lastColors??99;
 let totalSpecial=0;for(const x of V){let special=0;for(const y of V)if(y!==x&&!(adj[x]&1<<y)){const c=q-2-pop((adj[x]|adj[y])&all);if(c>rmax)return false;if(c===rmax)special++;}if(special>exp)return false;totalSpecial+=special;}if(totalSpecial>2*(options.maxSpecialEdges??100))return false;
 return true;
 }
 function fn(m){ const needed=m-3*ylines.length;if(needed<0)return;
 const caps=rd.map(n=>degMax-n);if(caps.some(v=>v<0)||caps.reduce((a,b)=>a+b,0)<2*needed)return;
 function fill(idx,n){if(!n){count++;if(ok()){passed++;options.visit?.(adj,ylines);const k=m+','+ylines.length;table[k]=(table[k]??0)+1;if(examples.length<3)examples.push({m,ylines:ylines.map(t=>t.slice()),adj:adj.slice()});}return;}
 if(caps.reduce((a,b)=>a+b,0)<2*n)return;
 for(let k=idx;k<=B2.length-n;k++){const [i,j]=B2[k];if(!caps[i]||!caps[j]||adj[i]&1<<j)continue;
 caps[i]--;caps[j]--;adj[i]|=1<<j;adj[j]|=1<<i;fill(k+1,n-1);caps[i]++;caps[j]++;adj[i]^=1<<j;adj[j]^=1<<i;}}
 fill(0,needed);
 }
 function triples(used,limit){
 if(ylines.length===limit){for(const m of ms)fn(m);return;}
 for(let a=0;a<=Math.min(used,q-3);a++)for(let b=a+1;b<=Math.min(Math.max(used,a+1),q-2);b++)for(let c=b+1;c<=Math.min(Math.max(used,b+1),q-1);c++){
 if(rd[a]>=degMax||rd[b]>=degMax||rd[c]>=degMax||adj[a]&(1<<b|1<<c)||adj[b]&1<<c)continue;
 const z=[a,b,c];ylines.push(z);for(const i of z) {rd[i]++;for(const j of z)if(i!==j)adj[i]|=1<<j;}
 triples(Math.max(used,c+1),limit);ylines.pop();for(const i of z){rd[i]--;for(const j of z)if(i!==j)adj[i]^=1<<j;}
 }}
 for(let t=options.minLines??0;t<=(options.maxLines??4);t++)triples(0,t);
 return {count,passed,table,examples};
}

// Extend a proper coloring by actual plane points; two colors of a triangle
// determine its third, and different triangles on one edge need different lines.
function colorTest(graph,model,omit){
const q=graph.adj.length,all=(1<<13)-1,U=all^omit,pts=Array.from({length:13},(_,i)=>i).filter(i=>U&1<<i),edges=[],ix=Array.from({length:q},()=>Array(q).fill(-1)),tri=[];
for(let i=0;i<q;i++)for(let j=0;j<i;j++)if(!(graph.adj[i]&1<<j)){ix[i][j]=ix[j][i]=edges.length;edges.push([j,i]);}
for(let i=0;i<q;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(ix[i][j]>=0&&ix[i][k]>=0&&ix[j][k]>=0)tri.push([ix[i][j],ix[i][k],ix[j][k]]);
const inc=edges.map((e,j)=>tri.filter(t=>t.includes(j)).map(t=>t.filter(h=>h!==j))), local=Array(13).fill(0);
for(const L of model.lines)if(L.every(x=>U&1<<x))for(const x of L)local[x]++;
const max=local.map(x=>7-x),pool=edges.map((e,j)=>pts.reduce((m,x)=>local[x]>=inc[j].length?m|1<<x:m,0)),N=edges.length,C=Array(N).fill(-1),used=Array(q).fill(0),cnt=Array(13).fill(0);
let nodes=0,sol=0,witness=null;
function domain(i){
 const [a,b]=edges[i];let res=pool[i]&~(used[a]|used[b]);for(const t of pts)if(cnt[t]>=max[t])res&=~(1<<t);
 for(const[j,k]of inc[i]){let c=C[j],d=C[k];if(c>=0&&d>=0){res&=1<<model.op[c][d];continue;}if(c<0&&d<0)continue;const e=c>=0?k:j,col=Math.max(c,d),[u,v]=edges[e];for(let z=res;z;z&=z-1){const bit=z&-z,t=31-Math.clz32(bit),w=model.op[col][t];if(w<0||!(pool[e]&1<<w)||(used[u]|used[v])&1<<w||cnt[w]>=max[w])res^=bit;}}
 return res;
}
function checkPartial(){const seen=edges.map(()=>new Set);
 for(const t of tri){const ks=t.filter(i=>C[i]>=0);if(ks.length<2)continue;const a=C[ks[0]],b=C[ks[1]],w=model.op[a][b];if(!(U&1<<w)||ks.length===3&&C[ks[2]]!==w)return false;const l=(1<<a)|(1<<b)|(1<<w);for(const i of t){if(seen[i].has(l))return false;seen[i].add(l);}}return true;}
function dfs(n){nodes++;if(n===N){sol++;witness??=C.slice();return;}let p=-1,pm=0,best=14;for(let i=0;i<N;i++)if(C[i]<0){const m=domain(i);if(!m)return;const s=m.toString(2).replace(/0/g,'').length;if(s<best||s===best&&inc[i].length>inc[p].length){best=s;p=i;pm=m;if(s===1)break;}}
 const [a,b]=edges[p];for(let z=pm;z;z&=z-1){const bit=z&-z,c=31-Math.clz32(bit);C[p]=c;used[a]|=bit;used[b]|=bit;cnt[c]++;if(checkPartial())dfs(n+1);cnt[c]--;used[a]^=bit;used[b]^=bit;C[p]=-1;if(sol)break;}
}dfs(0);return{nodes,sol,witness,edges};}

// For an eleven-vertex exterior with one marked triple, first enumerate its
// incidence with the other eight vertices, then fill their prescribed degrees.
function h10Graphs(){
const n=11,V=Array.from({length:n},(_,i)=>i),N=(1<<n)-1,S=[0,1,2],pop=x=>x.toString(2).replace(/0/g,'').length;
let mats=0,graphs=0,passed=0,unique=new Map;
const subsets=Array.from({length:1<<n},(_,i)=>i),five=subsets.filter(x=>pop(x)===5),six=subsets.filter(x=>pop(x)===6);
function valid(adj){let specials=0;for(let i=0;i<n;i++){let at=0;for(let j=0;j<n;j++)if(i!==j&&!(adj[i]&1<<j)){let cc=n-2-pop(adj[i]|adj[j]);if(cc>4)return false;if(cc===4)at++;}if(at>3)return false;specials+=at;}if(specials>18)return false;
 for(const s of five)if(V.every(i=>!(s&1<<i)||!(adj[i]&s)))return false;
 for(const s of six){let end=0,mat=true;for(const i of V)if(s&1<<i){let d=adj[i]&s;if(d&(d-1)){mat=false;break;}if(d)end++;}if(!mat)continue;if(end<6)return false;for(const x of V)if(!(s&1<<x)){const t=adj[x]&s;for(const v of V)if((s&1<<v)&&!(t&~((1<<v)|(adj[v]&s))))return false;}}
 return true;
}
function matrix(cols,lo,sum){if(cols.length===8){if(sum.some(r=>r!==2))return;mats++;const adj=Array(n).fill(0),deg=cols.map(mask=>3-pop(mask));adj[0]=6;adj[1]=5;adj[2]=3;
 for(let i=0;i<8;i++)for(let j=0;j<3;j++)if(cols[i]&1<<j){adj[3+i]|=1<<j;adj[j]|=1<<(3+i);}
 function fill(i){if(i===8){graphs++;if(!valid(adj))return;passed++;const key=canonical(adj,[S]);if(!unique.has(key))unique.set(key,{adj:adj.slice(),L:[S]});return;}
 const d=deg[i];function edges(j,k){if(!k){fill(i+1);return;}for(let s=j;s<=8-k;s++)if(deg[s]>0){deg[s]--;adj[i+3]|=1<<(s+3);adj[s+3]|=1<<(i+3);edges(s+1,k-1);deg[s]++;adj[i+3]^=1<<(s+3);adj[s+3]^=1<<(i+3);}}
 edges(i+1,d);}
 fill(0);return;}
 for(let x=lo;x<8;x++){const s=sum.map((a,i)=>a+((x>>i)&1));if(s.every(a=>a<=2&&a+7-cols.length>=2))matrix([...cols,x],x,s);}
}matrix([],0,[0,0,0]);return {mats,graphs,passed,reps:[...unique.values()]};
}

function verify() {
  const energies = models.map(localData);
  const representatives = new Map();
  let restricted = 0;
  const census = exteriorTables(10, [32,33], 7, {
    minLines:2, maxLines:4, colorMax:5, lastColors:1,
    visit(adj, lines) {
      let large = 0;
      for (let x = 0; x < 10; x++) for (let y = 0; y < x; y++) {
        if (adj[x] & (1 << y)) continue;
        const missing = (adj[x] | adj[y]).toString(2).replace(/0/g, '').length;
        if (8 - missing === 5) large++;
      }
      if (large > 2) return;
      restricted++;
      const key = canonical(adj, lines);
      if (!representatives.has(key)) representatives.set(key, {adj:adj.slice(), L:lines.map(line => line.slice())});
    }
  });
  // This first assertion justifies the additional two-edge condition used
  // to collect representatives: every surviving graph has exactly 32 edges,
  // two exterior lines and consequently all point degrees equal to seven.
  assert.deepEqual(census.table, {'13,2':5976});
  assert.deepEqual([census.count, restricted, representatives.size], [225033,5040,10]);
  let searches = 0, nodes = 0, largest = 0;
  for (const model of models) for (let a = 0; a < 13; a++) for (let b = 0; b < a; b++) {
    for (const graph of representatives.values()) {
      const result = colorTest(graph, model, (1 << a) | (1 << b));
      assert.equal(result.sol, 0);
      searches++;
      nodes += result.nodes;
      largest = Math.max(largest, result.nodes);
    }
  }
  assert.deepEqual([searches,nodes,largest], [1560,642084,1680]);
  const ten = h10Graphs();
  assert.deepEqual([ten.mats, ten.graphs, ten.passed], [16,21219,0]);
  return {energies, elevenPointTrace:{candidateGraphs:census.count, firstStage:census.passed, restricted, representatives:representatives.size, searches,nodes,largest}, tenPointTrace:{matrices:ten.mats, graphs:ten.graphs, survivors:ten.passed}};
}
if (require.main === module) console.log(JSON.stringify(verify(), null, 2));
module.exports = {verify};
