'use strict';
function signs(C,cover,special,models){
 const trim=p=>{while(p.length&&p.at(-1)===0n)p.pop();return p},add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))),
  sc=(p,k)=>trim(p.map(v=>v*k)),sub=(a,b)=>add(a,sc(b,-1n)),mul=(a,b)=>{if(!a.length||!b.length)return [];const z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z);};
 const Q=C.Q.map(BigInt),P=C.P.map(p=>p.map(z=>z.map(BigInt))),K=10000000000n,L=200557781673581021134778817087246769345421003578662689422014334114540588213986n,out=[];
 for(const p of cover)for(const b of p.cells){
  if(b.root<0)continue;const lo=BigInt(b.lo),hi=BigInt(b.hi),D=BigInt(p.den),root=special.roots.findIndex(r=>r.root===b.root&&r.factor.join()===p.factor.join()),
    m=models.find(z=>z.family==='conic'&&z.idx===C.idx&&z.ordinal===root);if(!m)throw Error('lost physical box');
  function lower(a){let h=[],power=1n;for(let j=a.length-1;j>=0;j--){power*=D;h=add([a[j]*power],mul([lo,hi-lo],h));}return h.length?h[0]+h.slice(1).reduce((n,v)=>n+(v<0n?v:0n),0n):0n;}
  const sign=lower(Q)>0n?1n:lower(sc(Q,-1n))>0n?-1n:0n;if(!sign)throw Error('no denominator sign');
  const pols=[];P.forEach((p,i)=>{const [x,y]=p,[cx,cy]=m.xy[i].map(BigInt),xx=sc(add(sc(x,2n),y),K);
   pols.push(sub(xx,sc(Q,6n*(cx-3n))),sub(sc(Q,6n*(cx+3n)),xx));
   for(const h of [L,L+1n]){const a=sc(y,K*h);pols.push(sub(a,sc(Q,6n*D*(cy-3n))),sub(sc(Q,6n*D*(cy+3n)),a));}});
  for(const f of pols)if(lower(sc(f,sign))<=0n)throw Error('unproved strict Cartesian inequality in family '+C.idx);
  out.push({ordinal:root,sign:Number(sign),checks:pols.length});
 }
 return out;
}
module.exports=signs;
if(require.main===module){const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),cover=require('./certify-all-real-conic-parameters.js'),G=read('seven-five-generic-conic-closure.json'),v=read('seven-five-conic-stars.json'),sp=read('seven-five-special-conic-closure.json'),m=read('seven-physical-observer-inputs.json');
 const out=G.map(f=>{const s=sp.find(r=>r.idx===f.idx),r=signs(v.find(x=>x.idx===f.idx),cover(f,s),s,m);return {idx:f.idx,roots:r.length,positiveDenominator:r.filter(q=>q.sign===1).length,inequalities:r.reduce((a,v)=>a+v.checks,0)};});console.log(JSON.stringify(out));}

