'use strict';
function replay(cases,chart,models,special){
 const abs=x=>x<0n?-x:x,fl=(x,d)=>d<0n?fl(-x,-d):x<0n?-((-x+d-1n)/d):x/d,ce=(x,d)=>-fl(-x,d),min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
 const Q=chart.Q.map(BigInt),P=chart.P.map(p=>p.map(a=>a.map(BigInt)));
 let words=0,coordinates=0,minimum=10n**120n;
 for(const row of cases)for(const cell of row.cells){
  if(cell.root<0)continue;
  const D=BigInt(row.den),L=200557781673581021134778817087246769345421003578662689422014334114540588213986n,H=L+1n;
  if(L*L>3n*D*D||H*H<3n*D*D)throw Error('sqrt bracket');
  const n=special.roots.findIndex(r=>r.root===cell.root&&r.factor.join()===row.factor.join()),model=models.find(m=>m.family==='conic'&&m.idx===chart.idx&&m.ordinal===n);
  const y=[BigInt(cell.lo),BigInt(cell.hi)],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],scale=(a,k)=>[a[0]*k,a[1]*k],
   mul=(a,b)=>{const v=a.flatMap(x=>b.map(z=>x*z));return [fl(min(v),D),ce(max(v),D)]},
   divide=(a,b)=>{if(b[0]<=0n&&b[1]>=0n)throw Error('zero interval denominator');const vs=a.flatMap(x=>b.map(z=>[fl(D*x,z),ce(D*x,z)]));return [min(vs.map(x=>x[0])),max(vs.map(x=>x[1]))]},
   evalPoly=a=>a.reduceRight((z,k)=>add([k*D,k*D],mul(y,z)),[0n,0n]);
  const q=scale(evalPoly(Q),6n),k=10000000000n;
  P.forEach((p,i)=>{const a=evalPoly(p[0]),b=evalPoly(p[1]),xy=[divide(add(scale(a,2n),b),q),divide(mul([L,H],b),q)];
   for(let t=0;t<2;t++){const [l,h]=xy[t],c=BigInt(model.xy[i][t]),e=min([l*k-(c-3n)*D,(c+3n)*D-h*k]);if(e<0n)throw Error('lost physical observer box');minimum=min([minimum,e]);coordinates++;}});
  words++;
 }
 return {family:chart.idx,words,coordinates,minimumSlackNumerator:String(minimum)};
}
module.exports=replay;
if(require.main===module){
 const fs=require('fs'),path=require('path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),cover=require('./certify-all-real-conic-parameters.js'),
  F=read('seven-five-generic-conic-closure.json'),special=read('seven-five-special-conic-closure.json'),charts=read('seven-five-conic-stars.json'),models=read('seven-physical-observer-inputs.json');
 const out=F.map(f=>{const old=special.find(a=>a.idx===f.idx);return replay(cover(f,old),charts.find(a=>a.idx===f.idx),models,old)});console.log(JSON.stringify(out));
}
