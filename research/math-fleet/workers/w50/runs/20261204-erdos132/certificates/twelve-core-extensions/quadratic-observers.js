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
function distance(a,b) {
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
function observerPool(core,total) {
  const pins=core.points.map(([x,y])=>point(x,y));
  const pinKeys=new Set(pins.map(pointKey));
  const old=new Set();
  for(let i=0;i<pins.length;i++)for(let j=0;j<i;j++)old.add(distance(pins[i],pins[j]));
  const labels=core.palette;
  if(labels.length!==old.size||!labels.every(k=>old.has('1@'+k+'/1')))throw Error('wrong core palette');
  const budget=total-old.size;
  if(core.points.length-2*budget<2)throw Error('two old spokes not forced');
  const all=new Map();
  function insert(p){const id=pointKey(p);if(!pinKeys.has(id))all.set(id,p);}
  for(let i=0;i<pins.length;i++)for(let j=0;j<i;j++){
    const a=pins[i],b=pins[j],U=b.x-a.x,V=b.y-a.y,S=norm(U,V);
    for(const f of labels)for(const g of labels){
      const h=f-g+S, delta=3*(4*S*f-h*h);
      if(delta<0)continue;
      const [factor,radical]=delta===0?[0,1]:squarefree(delta);
      for(const sign of (delta?[1,-1]:[1])){
        const p=point(6*S*a.x+3*h*U,6*S*a.y+3*h*V,
                      -sign*factor*(U+2*V),sign*factor*(2*U+V),radical,6*S);
        if(distance(p,a)!=='1@'+f+'/1'||distance(p,b)!=='1@'+g+'/1')throw Error('circle reconstruction');
        insert(p);
      }
    }
    for(let k=0;k<j;k++){
      const c=pins[k],W=c.x-a.x,L=c.y-a.y,T=norm(W,L);
      const aa=2*U+V, bb=U+2*V, cc=2*W+L, dd=W+2*L, det=aa*dd-bb*cc;
      if(!det)continue;
      const center=point(a.x*det+S*dd-bb*T,a.y*det+aa*T-cc*S,0,0,1,det);
      if(distance(a,center)!==distance(b,center)||distance(a,center)!==distance(c,center))throw Error('circumcenter');
      insert(center);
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
          ...gradeExtensions(pins,candidates,old,total,maxSize,distance)};
}
module.exports={classify,observerPool,distance,point,gradeExtensions};
if(require.main===module){
 const fs=require('fs'),path=require('path'),total=Number(process.argv[2]||9);
 const cores=JSON.parse(fs.readFileSync(path.join(__dirname,'triangular-cores.json'),'utf8'));
 console.log(JSON.stringify(cores.map(c=>classify(c,total)),null,2));
}
