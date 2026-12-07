'use strict';
const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');
const zlib=require('node:zlib');
function quadraticSectionWitness(n, matrices) {
  const mod = (x, q) => ((x % q) + q) % q;
  const divisors = [];
  let remain = n;
  for (let p = 2; p * p <= remain; p++) {
    if (remain % p) continue;
    let power = 1;
    while (remain % p === 0) {power *= p; remain /= p;}
    if (p > 2) divisors.push(p);
    else if (power >= 4) divisors.push(4);
  }
  if (remain > 2) divisors.push(remain);
  function inverse(a, p) {
    let b = p, s = 1, t = 0;
    while (b) {
      const k = Math.floor(a / b);
      [a, b] = [b, a % b]; [s, t] = [t, s - k * t];
    }
    return mod(s, p);
  }
  for (const q of divisors) for (const left of [false, true]) {
    const rows = matrices.map(([a,b,c,d]) => {
      if (left) [a,b,c,d] = [d,-b,-c,a];
      return [mod(a*b,q),mod(a*d+b*c,q),mod(c*d,q)];
    });
    const dot = (h, r) => r.reduce((v,c,i) => v+c*h[i],0);
    const unit = ([a,b,c]) => q === 4 ? (a*c-b*b)%2 !== 0 : mod(a*c-b*b,q) !== 0;
    const chosen = H => ({q, side:left ? 'left' : 'right', H});
    if (q === 4) {
      for (let a=0;a<4;a++) for (let b=0;b<4;b++) for (let c=0;c<4;c++) {
        const H=[a,b,c];
        if (H.find(x => x%2) === 1 && unit(H) && rows.every(r => !mod(dot(H,r),q))) return chosen(H);
      }
      continue;
    }
    const basis = [], used = new Set();
    for (const row of rows) {
      const r = row.slice();
      for (const [index,b] of basis) {
        const a = r[index];
        for(let j=0;j<3;j++) r[j]=mod(r[j]-a*b[j],q);
      }
      const index=r.findIndex(x=>x!==0);
      if(index<0) continue;
      const k=inverse(r[index],q);
      basis.push([index,r.map(v=>mod(v*k,q))]);
      used.add(index);
      if(basis.length===3) break;
    }
    if(basis.length===3)continue;
    const free=[0,1,2].filter(i=>!used.has(i));
    const tests=free.length===1?[[1]]:free.length===3?[[1,0,1]]:[[0,1],...Array.from({length:q},(_,j)=>[1,j])];
    for(const test of tests) {
      const H=[0,0,0];
      free.forEach((j,i)=>H[j]=test[i]);
      for(let i=basis.length-1;i>=0;i--){const [index,r]=basis[i];H[index]=mod(-dot(H,r),q);}
      if(unit(H)){
        if(!rows.every(r=>!mod(dot(H,r),q)))throw Error('nullspace');
        return chosen(H);
      }
    }
  }
  return null;
}
function verifyQuadraticPredecessors(maxN) {
  let checks=0,sections=0,ranks=0,exceptional=0,braid=0,sharp=null;
  for(let n=3;n<=maxN;n++){
    const mod=(v,q=n)=>(v%q+q)%q,pack=g=>g.reduce((k,x)=>k*n+x,0);
    const S=([a,b,c,d],s)=>s===1?[b,mod(-a),d,mod(-c)]:[mod(-b),a,mod(-d),c];
    const T=([a,b,c,d],e)=>[a,mod(b+e*a),c,mod(d+e*c)];
    const states=[[1,0,0,1]],idx=new Map([[pack(states[0]),0]]),depth=[0];
    for(let i=0;i<states.length;i++)for(const h of [S(states[i],1),S(states[i],-1),T(states[i],1),T(states[i],-1)]){
      const p=pack(h);if(idx.has(p))continue;idx.set(p,states.length);states.push(h);depth.push(depth[i]+1);
    }
    const distance=g=>depth[idx.get(pack(g))];
    for(const q of [3,4,5,7,8,9,11]){
      if(n%q)continue;const p=q%2===0?2:q%3===0?3:q;
      for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
        const H=[a,b,c];if(H.find(x=>x%p)!==1||(a*c-b*b)%p===0)continue;sections++;
        const contains=([u,v,w,z])=>(a*u*v+b*(u*z+v*w)+c*w*z)%q===0;
        const image=new Map();let second=0;
        for(let i=0;i<states.length;i++){
          const x=states[i],d=depth[i];if(d<2||!contains(x))continue;
          if(d===2){second++;continue;}checks++;
          let y;
          if(distance(S(x,1))===d-1)y=S(x,1);
          else if(distance(S(x,-1))===d-1){
            const z=S(x,-1),k=z[1],e=k<=n/2?1:-1;
            if(z[0]!==1||z[2]!==0||z[3]!==1||Math.min(k,n-k)+1!==d)throw Error('pure exception');
            y=[mod(k-e),n-1,1,0];exceptional++;
            if(contains(y))throw Error('exception remained inside');
            for(const f of [-1,1]){const v=T(y,f);if(contains(v)&&distance(v)===d){
              if(f!==e||distance(S(v,1))!==d-1)throw Error('braid replacement');braid++;
            }}
          }else y=distance(T(x,1))===d-1?T(x,1):T(x,-1);
          if(distance(y)!==d-1)throw Error('wrong predecessor rank');
          if(!image.has(d))image.set(d,new Set());
          const used=image.get(d),k=pack(y);if(used.has(k))throw Error('inward collision');used.add(k);
        }
        ranks+=image.size;
        if(n===9&&q===3&&a===1&&b===2&&c===2)sharp={n,q,H,second,first:depth.filter(d=>d===1).length};
      }
    }
  }
  return {maxN,checks,sections,ranks,exceptional,braid,sharp};
}
function fromEnvelope(p){const e=JSON.parse(fs.readFileSync(p));const raw=zlib.gunzipSync(Buffer.from(e.gzip_base64,'base64'));if(crypto.createHash('sha256').update(raw).digest('hex')!==e.sha256)throw Error('source hash '+p);return raw.toString().trimEnd().split('\n').map(s=>JSON.parse(s));}
function compareMatrices(worker){
 const areas=path.join(worker,'enumeration','row-fiber');let terminals=[];
 for(const f of fs.readdirSync(areas).sort())if(/^signed-row-fibers-.*\.json$/.test(f)){for(const r of fromEnvelope(path.join(areas,f))){if(r.n>=1025&&r.n<=1340)terminals.push([r.n,r.terminal.length,quadraticSectionWitness(r.n,r.terminal)]);}}
 terminals.sort((a,b)=>a[0]-b[0]);if(terminals.length!==316||terminals.some((a,i)=>a[0]!==1025+i))throw Error('missing exact levels');
 const upper=[];
 for(const n of [1035,1105,2048]){const u=n===2048?JSON.parse(fs.readFileSync(path.join(worker,'geometry','borel-census','2048-exact-four-coordinate-upper-layers.json'))):fromEnvelope(path.join(areas,'upper-'+n+'.json'))[0];const start=u.first??u.j,end=u.D??u.rank.length-1;for(let j=start;j<=end;j++){const X=n===2048?u.upper[j-start]:u.selected.filter(x=>x[0]===j).map(x=>x.slice(1));upper.push([n,j,X.length,quadraticSectionWitness(n,X)]);}}
 return {sourceCommit:'3f56b27ddab76cd9114fd0502a3f85b4b1954d9c',terminals,upper};
}
if(require.main===module){const worker=process.argv[2]??path.resolve(__dirname,'..');console.log(JSON.stringify({direct:verifyQuadraticPredecessors(Number(process.argv[3]??24)),...compareMatrices(worker)}));}
module.exports={quadraticSectionWitness,verifyQuadraticPredecessors,compareMatrices};
