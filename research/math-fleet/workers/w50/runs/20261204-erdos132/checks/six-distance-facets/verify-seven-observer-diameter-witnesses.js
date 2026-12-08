'use strict';
function findWitness(m){
  const S=10n**22n,T=10n**12n,mn=(a,b)=>a<b?a:b,mx=(a,b)=>a>b?a:b;
  const fl=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ce=(a,b)=>-fl(-a,b);
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],tw=a=>a.map(n=>2n*n);
  const neg=a=>[-a[1],-a[0]],mul=(a,b)=>{const k=a.flatMap(x=>b.map(y=>x*y));return [fl(k.reduce(mn),S),ce(k.reduce(mx),S)]};
  const sq=a=>[a[0]<=0n&&a[1]>=0n?0n:fl(mn(a[0]**2n,a[1]**2n),S),ce(mx(a[0]**2n,a[1]**2n),S)];
  const div=(a,b)=>{if(b[1]<0n)return div(neg(a),neg(b));if(b[0]<=0n)throw Error('zero');
    const p=a.flatMap(x=>b.map(y=>[fl(x*S,y),ce(x*S,y)]));return [p.map(q=>q[0]).reduce(mn),p.map(q=>q[1]).reduce(mx)]};
  const norm=p=>add(sq(p[0]),sq(p[1])),diff=(p,q)=>p.map((v,i)=>sub(v,q[i])),distance=(p,q)=>norm(diff(p,q));
  const pins=m.xy.map(p=>p.map(z=>[(BigInt(z)-3n)*T,(BigInt(z)+3n)*T])),old=[];
  for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)old.push({a,b,r:distance(pins[a],pins[b])});
  const proofs=[];
  for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)for(let k=j+1;k<7;k++){
    const [a,b]=diff(pins[j],pins[i]).map(tw),[c,d]=diff(pins[k],pins[i]).map(tw);
    const det=sub(mul(a,d),mul(b,c));if(det[0]<=0n&&det[1]>=0n)continue;
    const U=sub(norm(pins[j]),norm(pins[i])),V=sub(norm(pins[k]),norm(pins[i]));
    const center=[div(sub(mul(U,d),mul(b,V)),det),div(sub(mul(a,V),mul(c,U)),det)];
    const ds=pins.map(p=>distance(center,p));
    let witness=null;
    for(let x=0;x<7&&!witness;x++)for(let y=0;y<7&&!witness;y++)
      if(ds[x][1]<ds[y][0])witness={t:[i,j,k],spoke:x,target:[y,y],old:false};
    if(!witness)for(let x=0;x<7&&!witness;x++)for(const e of old)
      if(ds[x][1]<e.r[0]){witness={t:[i,j,k],spoke:x,target:[e.a,e.b],old:true};break}
    if(witness)proofs.push(witness);
  }
  if(!proofs.length)throw Error('all-diameter observer escaped at '+m.idx);
  return {proof:proofs[0],checked:proofs.length};
}
module.exports=findWitness;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
 const rows=read('seven-physical-observer-inputs.json').map(findWitness),expected=read('seven-observer-diameter-witnesses.json');
 if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error('circumcenter witness changed');
 console.log(JSON.stringify({cores:rows.length,distinctRadii:rows.filter(r=>!r.proof.old).length,
   shorterThanOld:rows.filter(r=>r.proof.old).length,minWitnesses:Math.min(...rows.map(r=>r.checked))}));
}
