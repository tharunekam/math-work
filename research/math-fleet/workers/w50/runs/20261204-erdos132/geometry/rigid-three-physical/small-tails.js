'use strict';
/* Small optional terminal replay for circular and Eisenstein-rational marker positions. */
function cyclotomicOrder(h){
  const d=h.length-1;if(h.at(-1)!==1)return null;
  let v=Array(d).fill(0n);v[0]=1n;
  const H=h.map(BigInt);
  for(let n=1;n<=180;n++){
    const t=v.at(-1);v=[0n,...v.slice(0,-1)].map((a,j)=>a-t*H[j]);
    if(v[0]===1n&&v.slice(1).every(x=>x===0n))return n;
  }
  return null;
}
function eisenstein(m,model,h){
  if(model.torsion!==6||h.length!==3)return null;
  const [c,b,a]=h,K=(4*a*c-b*b)/3,t=Math.sqrt(K);
  if(!Number.isSafeInteger(t))return null;
  const phases=[[2,0],[1,1],[-1,1],[-2,0],[-1,-1],[1,-1]];
  const pins=[[0,0],...model.pins.map(([_,j])=>phases[(j%6+6)%6].map(n=>a*n))];
  const dist=(x,y)=>(x[0]-y[0])**2+3*(x[1]-y[1])**2;
  const old=[];for(let i=0;i<5;i++)for(let j=0;j<i;j++){const H=dist(pins[i],pins[j]);if(!old.includes(H))old.push(H);}
  if(old.length!==3)throw Error('incorrect old palette');
  return [-1,1].map(sign=>{
    const x=[-b,sign*t],H=[...old,...pins.map(p=>dist(p,x))];
    if(H.some(v=>!Number.isSafeInteger(v)))throw Error('unsafe integer');
    const degenerate=H.includes(0)||new Set(H).size!==8;
    if(degenerate)return {sign,scaledHues:H,degenerate};
    const sites=[],[u,v]=pins[1],[s,w]=pins[2],det=6*(u*w-s*v);
    for(const a of H)for(const b of H)for(const c of H){
      const e=a-b+dist(pins[0],pins[1]),f=a-c+dist(pins[0],pins[2]);
      const p=[3*(w*e-v*f),u*f-s*e];
      const step=q=>dist(p,q.map(x=>det*x));const allowedH=H.map(h=>h*det*det);const ds=[step(pins[0]),...pins.slice(3).map(step),step(x)];
      if(ds.concat(allowedH).some(v=>!Number.isSafeInteger(v)))throw Error('unsafe squared distance');
      const good=ds[0]===det*det*a&&ds.slice(1).every(z=>allowedH.includes(z));
      if(good)sites.push(p);
    }
    const Hs=new Set(H.map(v=>v*det*det));if(!Number.isSafeInteger(4*Math.max(...Hs)))throw Error('unsafe mutual distance');
    const allowed=(a,b)=>Hs.has(dist(a,b));
    const pts=[...pins,x].map(p=>p.map(c=>det*c)).concat(sites);
    const Bs=pts.map(p=>p.map(BigInt));
    const norm=p=>p[0]*p[0]+3n*p[1]*p[1],vec=(a,b)=>[a[0]-b[0],a[1]-b[1],norm(a)-norm(b)];
    const cross=(a,b)=>a[0]*b[1]-a[1]*b[0];
    const det3=(a,b,c)=>cross(a,b)*c[2]+cross(b,c)*a[2]+cross(c,a)*b[2];
    const lines=new Map(),circles=new Map();
    function catalog(v,k){
      if(v.length<k)return;
      const name=v.join(),bucket=k===4?lines:circles;bucket.set(name,v);
    }
    for(let i=0;i<Bs.length;i++)for(let j=0;j<i;j++){
      const a=vec(Bs[j],Bs[i]);
      catalog(Bs.map((p,n)=>cross(a,vec(p,Bs[i]))===0n?n:-1).filter(n=>n>=0),4);
      for(let k=0;k<j;k++){const b=vec(Bs[k],Bs[i]);if(!cross(a,b))continue;
        catalog(Bs.map((p,n)=>det3(a,b,vec(p,Bs[i]))===0n?n:-1).filter(n=>n>=0),5);}
    }
    const limits=[...[...lines.values()].map(v=>[v,4]),...[...circles.values()].map(v=>[v,5])];
    const fixed=[0,1,2,3,4,5];
    const ok=sel=>limits.every(([set,k])=>set.filter(v=>sel.includes(v)).length<k);
    let best=0;
    function run(picked,left){best=Math.max(best,picked.length);for(let k=0;k<left.length;k++){if(picked.length+left.length-k<=best)return;
      const p=[...picked,left[k]];if(ok(fixed.concat(p.map(v=>v+6))))run(p,left.slice(k+1).filter(j=>allowed(sites[left[k]],sites[j])));}}
    if(ok(fixed))run([],sites.map((_,i)=>i));return {sign,scaledHues:H,degenerate,possibleSites:sites.length,
      forbiddenLines:lines.size,forbiddenCircles:circles.size,forbiddenFixed:!ok(fixed),upper:ok(fixed)?6+best:0};
  });
}
function grade(frames,models){
  const result=[];
  for(const f of frames){
    const tails=f.physicalPackets.flatMap(v=>v.data.rows.filter(q=>q.tails.length));
    const ranks=tails.map(r=>{const ord=cyclotomicOrder(r.h);
      return {h:r.h,signedBindings:r.tails.length,...(ord?{unitOrder:ord}:{eisenstein:eisenstein(f.model,models[f.model],r.h)})};});
    const unresolved=ranks.reduce((n,v)=>n+(v.unitOrder||v.eisenstein?.every(w=>w.degenerate||w.upper<17)?0:v.signedBindings),0);
    result.push({model:f.model,firstPolynomials:f.possibleFirstPolynomials,signedPhysical:f.physicalBindings,
      intervalTails:f.openBindings,terminal:ranks,unresolved});}
  return result;
}
module.exports={grade,cyclotomicOrder,eisenstein};
if(require.main===module){
 const fs=require('node:fs'),[models,...packets]=process.argv.slice(2),read=f=>JSON.parse(fs.readFileSync(f));
 console.log(JSON.stringify(grade(packets.map(read),read(models)),null,2));
}
