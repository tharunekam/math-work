'use strict';
const fs = require('node:fs');
const path = require('node:path');
const zlib = require('node:zlib');
const crypto = require('node:crypto');
function readEnvelope(filename) {
  const envelope=JSON.parse(fs.readFileSync(filename));
  const raw=zlib.gunzipSync(Buffer.from(envelope.gzip_base64,'base64'));
  if(crypto.createHash('sha256').update(raw).digest('hex')!==envelope.sha256)throw Error('source hash '+filename);
  return raw.toString().trimEnd().split('\n').map(JSON.parse);
}
function planePredecessors(n,levels,first) {
  const mod=x=>(x%n+n)%n, pack=g=>g.reduce((v,x)=>v*n+x,0), known=new Set(),rows=[];
  function neighbors([a,b,c,d]) {return [[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],
    [a,mod(b+a),c,mod(d+c)],[a,mod(b-a),c,mod(d-c)],[mod(-c),mod(-d),a,b],[c,d,mod(-a),mod(-b)],
    [mod(a+c),mod(b+d),c,d],[mod(a-c),mod(b-d),c,d]].map(pack).filter(k=>!known.has(k));}
  for(let i=levels.length-1;i>=0;i--){
    const X=levels[i];for(const x of X)known.add(pack(x));
    const sources=[0,0,0],preds=Array.from({length:3},()=>new Set());
    for(const x of X){
      const zero=(x[0]+x[3])%n===0,equal=x[0]===x[3],tests=[zero,equal,zero||equal];
      for(let j=0;j<3;j++)if(tests[j]){sources[j]++;for(const y of neighbors(x))preds[j].add(y);}
    }
    const extra=[];if(n===2048&&first+i===51){const supplement=[[1,1,1600,1601],[1,65,2046,1919],[1,1983,2,1919]];const occupied=new Set(preds[2]);for(const x of supplement){if(!X.some(g=>g.every((v,j)=>v===x[j])))throw Error('supplement absent');const ys=[...new Set(neighbors(x).filter(k=>!occupied.has(k)))];ys.forEach(k=>occupied.add(k));extra.push([x,ys.length]);}if(occupied.size!==X.length)throw Error('supplement checks');}
    rows.push({n,d:first+i,sphere:X.length,sources,predecessors:preds.map(g=>g.size),extra});
  }
  return rows;
}
function verify(worker) {
  const base=path.join(worker,'enumeration','row-fiber'),rows=[],terminals=[];
  for(const f of fs.readdirSync(base).sort())if(/^signed-row-fibers-.*\.json$/.test(f))for(const o of readEnvelope(path.join(base,f))){
    if(o.n<1025||o.n>1340)continue;const n=o.n,X=o.terminal;
    const z=X.filter(g=>(g[0]+g[3])%n===0).length,e=X.filter(g=>g[0]===g[3]).length;
    const both=X.filter(g=>(g[0]+g[3])%n===0||g[0]===g[3]).length;terminals.push([n,X.length,z,e,both]);
  }
  for(const n of [1035,1105,2048]){const o=n===2048?JSON.parse(fs.readFileSync(path.join(worker,'geometry','borel-census','2048-exact-four-coordinate-upper-layers.json'))):readEnvelope(path.join(base,'upper-'+n+'.json'))[0];const first=o.first??o.j;const levels=n===2048?o.upper:o.rank.slice(first).map((size,k)=>{const X=o.selected.filter(v=>v[0]===k+first).map(v=>v.slice(1));if(X.length!==size)throw Error('rank support');return X;});rows.push(...planePredecessors(n,levels,first));}
  return {sourceCommit:'3f56b27ddab76cd9114fd0502a3f85b4b1954d9c',terminals:terminals.sort((a,b)=>a[0]-b[0]),upper:rows};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv[2]??path.resolve(__dirname,'..'))));
module.exports={planePredecessors,verify};
