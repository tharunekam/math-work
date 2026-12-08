"use strict";
const base=require("./verify_eight_seven_chords.js");
const {offaxisCircleFamily,axialCircleFamily,rootAtoms,extendRootAtoms}=base;
const fast=process.argv.includes("--precheck");
const fastRing=fast?require("./six-joint-certified-polynomial-precheck.js").fastRing:null;
const circleField=order=>fast?fastRing(base.circleField(order),order):base.circleField(order);
const rationalCircleField=order=>fast?fastRing(base.rationalCircleField(order),order):base.rationalCircleField(order);
function jointSix(chart,pinnedCount=6,lineCap=4,chargeCenter=false,saveCritical=false){
  const h=chart.h,sites=chart.sites,k=1+Math.max(...sites.map(v=>v[0])),degree=2*(k-1);
  const miss=Array.from({length:k*h},(_,i)=>i).filter(i=>!sites.some(([l,j])=>l*h+j===i));
  const ring=circleField(2*h),{one,zero,root,scale,plus,minus,times,shift,gcd,quo,pack}=ring;
  const parse=s=>s?s.split(";").map(c=>c.split(",").map(BigInt)):[];
  function embed(s){
    const a=parse(s),v=[];
    for(let i=0;i<a.length;i++){
      const coeff=a[i].reduce((b,x,j)=>b.map((u,t)=>u+x*root(2*j)[t]),zero);
      v.push(coeff);if(i+1<a.length)v.push(zero);
    }
    return pack(v);
  }
  const all=new Map(),keep=row=>all.set([row.p,row.x,row.y,row.d].join("|"),row);
  const off=offaxisCircleFamily(h,k,miss,h<3?rationalCircleField(h):circleField(h),pinnedCount,
    e=>keep({p:embed(e.p),x:embed(e.x),y:embed(e.y),d:embed(e.d)}),null,true);
  const offRecords=all.size;
  const mono=(n,j)=>shift([root(j)],n);
  let axialRecords=0;
  const exceptionalAxes=[];
  for(let a=0;a<=degree;a++)for(let j=0;j<h;j++){
    const paired=sites.reduce((n,[x,y],i)=>n+sites.slice(i+1).filter(([u,v])=>x+u===a&&(y+v)%h===j).length,0);
    if(paired&&sites.length-paired<2+(8-chart.classes)){exceptionalAxes.push({axis:a,phase:j});continue;}
    const v=axialCircleFamily(h,k,miss,a,j,h===1?rationalCircleField(2):ring,pinnedCount,true);if(!v)continue;
    for(const rec of v.records){axialRecords++;const N=parse(rec.n),D=parse(rec.d);
      keep({p:rec.p,x:pack(times(N,mono(degree+a,j))),y:pack(times(N,mono(degree-a,-j))),d:pack(shift(D,degree))});
    }
  }
  const rows=Array.from(all.values(),r=>({...r,P:parse(r.p),X:parse(r.x),Y:parse(r.y),D:parse(r.d)})),allAtoms=[];
  const generic=[];
  for(const r of rows.filter(row=>!row.P.length)){
    if(!generic.some(a=>!minus(times(a.X,r.D),times(r.X,a.D)).length&&!minus(times(a.Y,r.D),times(r.Y,a.D)).length))generic.push(r);
  }
  function visit(P){
    const points=[];
    for(const r of rows){if(gcd(P,r.P).length!==P.length)continue;
      let same=false;
      for(const a of points){
        let eq=gcd(P,minus(times(a.X,r.D),times(r.X,a.D)));if(eq.length<=1)continue;
        eq=gcd(eq,minus(times(a.Y,r.D),times(r.Y,a.D)));if(eq.length<=1)continue;
        if(eq.length===P.length){same=true;break;}
        visit(eq);visit(quo(P,eq));return;
      }
      if(!same)points.push(r);
    }
    allAtoms.push({polynomial:pack(P),sites:points.map(({x,y,d})=>({x,y,d}))});
  }
  for(const atom of rootAtoms(ring,rows.map(r=>r.p)))visit(atom);
  const omitCenter=chargeCenter&&exceptionalAxes.length>0,calibratedBase=pinnedCount+(omitCenter?0:1);
  const end=extendRootAtoms({h,k,miss,pinnedCount,omitCenter,criticalSize:saveCritical?17-lineCap*exceptionalAxes.length:0,orderCap:16-lineCap*exceptionalAxes.length,a:allAtoms},ring);
  return {h,k,miss,offPolynomials:off.polynomials.length,offRecords,axialRecords,atoms:allAtoms.length,terminal:end.length,
    classes:end.reduce((a,v)=>(a[v.maximum]=(a[v.maximum]||0)+1,a),{}),maximum:Math.max(calibratedBase+generic.length,...end.map(r=>r.maximum)),
    ...(saveCritical?{critical:end.filter(e=>e.maximum+lineCap*exceptionalAxes.length>=17)}:{}),
    ...(generic.length?{genericSites:generic.length}:{}),
    ...(exceptionalAxes.length?{exceptionalAxes,[lineCap===4?"orderBoundWithFourCollinear":"orderBoundWithThreeCollinear"]:Math.max(calibratedBase+generic.length,...end.map(r=>r.maximum))+lineCap*exceptionalAxes.length}:{})};
}
module.exports={jointSix};
if(require.main===module){
const cutoff=process.argv.includes("--seven-cutoff")?"7":process.argv.includes("--six-cutoff")?"6":null;
const charts=cutoff?require("./six-circular-smaller-palettes.json")[cutoff].charts.continuous:require("./six-circular-angular-sections.json").charts.continuous;
for(const v of process.argv.slice(2).filter(x=>x!=="--precheck"&&x!=="--six-cutoff"&&x!=="--seven-cutoff")){const i=Number(v);if(!Number.isInteger(i)||!charts[i]||charts[i].classes<6)throw Error("expected a six/seven/eight-chord chart index");console.log(JSON.stringify({index:i,...jointSix(charts[i])}));}
}
