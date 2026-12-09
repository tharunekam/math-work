'use strict';
// Axial coordinates use the triangular-lattice squared norm x*x + x*y + y*y.
// A point is ((x+u*sqrt(r))/d, (y+v*sqrt(r))/d), with squarefree r.
function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a); }
function checked(a) { if(!Number.isSafeInteger(a)) throw Error('integer overflow'); return a; }
function squarefree(a) {
  let factor=1;
  for(let j=2;j*j<=a;j++)while(a%(j*j)===0){a/=j*j;factor*=j;}
  return [factor,a];
}
function point(x,y,u=0,v=0,r=1,d=1) {
  if(d<0){d=-d;x=-x;y=-y;u=-u;v=-v;}
  if(!u&&!v)r=1;
  if(r===1){x+=u;y+=v;u=0;v=0;}
  const g=[x,y,u,v].reduce(gcd,d);
  return {x:x/g,y:y/g,u:u/g,v:v/g,r,d:d/g};
}
function pointKey(p){return [p.x,p.y,p.u,p.v,p.r,p.d].join(',');}
function norm(x,y){return checked(checked(x*x)+checked(x*y)+checked(y*y));}
function bilinear(x,y,u,v){return checked(checked(2*x*u)+checked(x*v)+checked(y*u)+checked(2*y*v));}
function metricDistance([A,B,C]) {
 const norm=(x,y)=>checked(checked(A*x*x)+checked(B*x*y)+checked(C*y*y));
 const bilinear=(x,y,u,v)=>checked(checked(2*A*x*u)+checked(B*x*v)+checked(B*y*u)+checked(2*C*y*v));
 return function distance(a,b) {
  const x=checked(a.x*b.d-b.x*a.d), y=checked(a.y*b.d-b.y*a.d);
  const u=a.u*b.d,v=a.v*b.d,w=-b.u*a.d,t=-b.v*a.d;
  const terms=new Map([[1,checked(norm(x,y)+checked(a.r*norm(u,v))+checked(b.r*norm(w,t)))]]);
  function add(radical,k){if(k)terms.set(radical,checked((terms.get(radical)||0)+k));}
  add(a.r,bilinear(x,y,u,v));add(b.r,bilinear(x,y,w,t));
  const common=gcd(a.r,b.r);
  add((a.r/common)*(b.r/common),checked(common*bilinear(u,v,w,t)));
  const denominator=checked((a.d*b.d)**2);
  const parts=[...terms].filter(([,k])=>k).sort((p,q)=>p[0]-q[0]);
  const factor=parts.reduce((c,[,k])=>gcd(c,k),denominator);
  return parts.map(([s,k])=>s+'@'+(k/factor)).join(',')+'/'+(denominator/factor);
}
}
const distance=metricDistance([1,1,1]);
function bisectorLines(c){
 const [A,B,C]=c.form||[1,1,1],out=new Map();
 const norm=(x,y)=>A*x*x+B*x*y+C*y*y;
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 for(let i=0;i<c.points.length;i++)for(let j=0;j<i;j++){
  const [x,y]=c.points[i],[z,w]=c.points[j],u=x-z,v=y-w;
  let a=2*A*u+B*v,b=B*u+2*C*v,h=norm(x,y)-norm(z,w);
  const g=gcd(gcd(a,b),h)*(a<0||(a===0&&b<0)?-1:1);a/=g;b/=g;h/=g;
  const key=[a,b,h].join(',');if(!out.has(key))out.set(key,{a,b,h,pairs:[]});
  out.get(key).pairs.push([i,j]);
 }
 return [...out.values()];
}
function observerPool(core,total,allowUncalibrated=false) {
  const metric=core.form||[1,1,1], [A,B,C]=metric, T=4*A*C-B*B;
  const distance=metricDistance(metric);
  const norm=(x,y)=>checked(A*x*x+B*x*y+C*y*y);
  const pins=core.points.map(([x,y])=>point(x,y));
  const pinKeys=new Set(pins.map(pointKey));
  const old=new Set();
  for(let i=0;i<pins.length;i++)for(let j=0;j<i;j++)old.add(distance(pins[i],pins[j]));
  const labels=core.palette;
  if(labels.length!==old.size||!labels.every(k=>old.has('1@'+k+'/1')))throw Error('wrong core palette');
  const budget=total-old.size;
  const needOld=core.points.length-2*budget;
  if(needOld<=1 && pins.length-1<=budget)throw Error('no mixed calibration guaranteed');
  const all=new Map();
  function insert(p){const id=pointKey(p);if(!pinKeys.has(id))all.set(id,p);}
  function intersect(a,U,V,h,f,accept){
      const S=norm(U,V),delta=T*(4*S*f-h*h);
      if(delta<0)return;
      const [factor,radical]=delta===0?[0,1]:squarefree(delta);
      for(const sign of (delta?[1,-1]:[1])){
        const p=point(2*T*S*a.x+T*h*U,2*T*S*a.y+T*h*V,
                      -sign*factor*(B*U+2*C*V),sign*factor*(2*A*U+B*V),radical,2*T*S);
        if(distance(p,a)!=='1@'+f+'/1'||!accept(p))throw Error('circle reconstruction');
        insert(p);
      }
  }
  for(let i=0;i<pins.length;i++)for(let j=0;j<i;j++){
    const a=pins[i],b=pins[j],U=b.x-a.x,V=b.y-a.y,S=norm(U,V);
    for(const f of labels)for(const g of labels)intersect(a,U,V,f-g+S,f,p=>distance(p,b)==='1@'+g+'/1');
    if(needOld<=1){
      for(const c of pins)for(const f of labels){
        const h=norm(b.x-c.x,b.y-c.y)-norm(a.x-c.x,a.y-c.y);
        intersect(c,U,V,h,f,p=>distance(p,a)===distance(p,b));
      }
    }
    for(let k=0;k<j;k++){
      const c=pins[k],W=c.x-a.x,L=c.y-a.y,T=norm(W,L);
      const aa=2*A*U+B*V, bb=B*U+2*C*V, cc=2*A*W+B*L, dd=B*W+2*C*L, det=aa*dd-bb*cc;
      if(!det)continue;
      const center=point(a.x*det+S*dd-bb*T,a.y*det+aa*T-cc*S,0,0,1,det);
      if(distance(a,center)!==distance(b,center)||distance(a,center)!==distance(c,center))throw Error('circumcenter');
      insert(center);
    }
  }
  if(needOld<1){
    const lines=bisectorLines(core);
    if(!allowUncalibrated && (pins.length-budget<2||lines.some(l=>l.pairs.length>=pins.length-budget)))
      throw Error('uncalibrated common bisector needs separate grading');
    for(let i=0;i<lines.length;i++)for(let j=0;j<i;j++){
      const a=lines[i],b=lines[j],det=a.a*b.b-b.a*a.b;
      if(det)insert(point(a.h*b.b-b.h*a.b,a.a*b.h-b.a*a.h,0,0,1,det));
    }
  }
  const candidates=[...all.values()].filter(p=>new Set(pins.map(v=>distance(p,v)).filter(x=>!old.has(x))).size<=budget);
  return {pins,candidates,old,pool:all.size};
}
function gradeExtensions(pins,candidates,old,total,maxSize,distance) {
  const sites=[...pins,...candidates], ids=new Map();
  function id(d){if(!ids.has(d))ids.set(d,ids.size);return ids.get(d);}
  const rows=sites.map((p,i)=>sites.slice(0,i).map(q=>id(distance(p,q))));
  const frequencies=new Int16Array(ids.size), selected=pins.map((_,i)=>i),hist={};
  for(const j of selected)for(const c of rows[j])frequencies[c]++;
  const violations=[];
  function count(start,colors){
    const n=selected.length, row=hist[n]??={count:0,minRare:n*n,minPeak:n*n};row.count++;
    let peak=0,rare=0;
    for(const m of frequencies)if(m){peak=Math.max(peak,m);if(m<=n)rare++;}
    row.minRare=Math.min(row.minRare,rare);row.minPeak=Math.min(row.minPeak,peak);
    if(n>=19&&rare<2)violations.push(selected.map(i=>sites[i]));
    if(n===maxSize)return;
    for(let j=start;j<sites.length;j++){
      let fresh=0;for(const i of selected)if(frequencies[rows[j][i]]++===0)fresh++;
      if(colors+fresh<=total){selected.push(j);count(j+1,colors+fresh);selected.pop();}
      for(const i of selected)frequencies[rows[j][i]]--;
    }
  }
  count(pins.length,old.size);
  return {hist,violations};
}
function classify(core,total,maxSize=32) {
  const {pins,candidates,old,pool}=observerPool(core,total);
  return {old:old.size,pool,candidates:candidates.length,irrational:candidates.filter(p=>p.r!==1).length,
          ...gradeExtensions(pins,candidates,old,total,maxSize,metricDistance(core.form||[1,1,1]))};
}
module.exports={classify,observerPool,distance,point,gradeExtensions,metricDistance,bisectorLines};
if(require.main===module){
 const fs=require('fs'),path=require('path'),total=Number(process.argv[2]||9);
 const cores=JSON.parse(fs.readFileSync(path.join(__dirname,'triangular-cores.json'),'utf8'));
 console.log(JSON.stringify(cores.map(c=>classify(c,total)),null,2));
}
