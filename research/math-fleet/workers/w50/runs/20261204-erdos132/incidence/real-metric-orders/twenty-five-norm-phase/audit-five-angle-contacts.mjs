// Opposite to a pinned marked rhombus no 120-degree short-edge triple lies in a calibrated five-distance digit.
import {examine,rhombus} from "./triangle-frame-constraints.mjs";
import {chart,L,Q,gcd,ca,norm,sub,add,checked} from "./ordinary-five-palette-frequency.mjs";
function bankStats(r,exception,withFourth){const {P}=r;let pts=[],den=3*L,mod5=x=>(x%5+5)%5;
if(exception){const v=exception.split(',').map(Number),g=gcd(v[0],v[1]),p=-v[0]/g,q=v[1]/g,val=(u)=>u[0]*q*q+u[1]*p*q+u[2]*p*p;
 const actual=P.map(val),l=L*q;for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){const a=actual[i],u=a+l*l-actual[j],v=a+l*l-actual[k],X=2*u-v,Y=2*v-u;if(Q(X,Y)!==checked(9*l*l*a))continue;
 // All numerators are divisible by q: candidate coordinates are affine in parameter.
 if(X%q||Y%q)throw Error('nonaffine pin');pts.push({x:X/q,y:Y/q,k:mod5(X/q)+','+mod5(Y/q),v:[i,j,k]});}den=3*L*q;if(withFourth){pts=pts.filter(p=>{const [i,j,k]=p.v,w=actual.indexOf(actual[j]+actual[k]-actual[i]+l*l);if(w<0)return false;p.v.push(w);return true;});}
}else for(const p of r.points)pts.push({x:p.x[0],y:p.y[0],s:[p.x[1],p.y[1]],k:mod5(p.x[1])+','+mod5(p.y[1]),v:[...p.r]});
if(!exception&&withFourth)pts=pts.filter(p=>{const [i,j,k]=p.v,w=P.findIndex(d=>d.join(',')===add(sub(add(P[j],P[k]),P[i]),ca).join(','));if(w<0)return false;p.v.push(w);return true;});
const by={};for(const p of pts)(by[p.k]??=[]).push(p);const out={};for(const G of Object.values(by)){if(!exception&&new Set(G.map(p=>p.s.join(','))).size!==1)throw Error('nonconstant group');for(let mask=1;mask<1<<G.length;mask++){const vv=G.filter((_,i)=>mask>>i&1),w=vv.length,df=vv.flatMap((v,i)=>vv.slice(0,i).map(u=>Q(v.x-u.x,v.y-u.y))),f=Array(5).fill(0);for(const p of vv)for(const j of p.v)f[j]++;const rr=(L*den)**2;const typ=w===2&&df[0]===rr?"2s":w===3&&df.every(d=>d===rr)?'T':w===3&&df.filter(d=>d===rr).length===2&&df.includes(3*rr)?'V':w===4&&df.every(d=>d===rr||d===3*rr)&&df.filter(d=>d===rr).length===5?'R':null;for(const k of [String(w),...(typ?[typ]:[])]){(out[k]??=new Map()).set(f.join(","),f);}}}return Object.fromEntries(Object.entries(out).map(([k,V])=>[k,[...V.values()]]));}

function chartTables(p){const r=chart(p),exceptions=new Set(Object.keys(r.others));for(const pin of r.points){const [i,j,k]=pin.r,fourth=add(sub(add(r.P[j],r.P[k]),r.P[i]),ca);for(const d of r.P){const e=norm(sub(fourth,d)),v=e.findLastIndex(x=>x!==0);if(v>=0&&e[v]%5===0)exceptions.add(e.join(','));}}
 const tables=[];for(const e of [null,...exceptions]){if(e&&+e.split(',')[2]!==0)throw Error("nonlinear exception");const T=bankStats(r,e,false),R=bankStats(r,e,true),rows={};for(const [k,V] of Object.entries(T)){if(['1','2','2s','3','T','V','R'].includes(k))rows['T'+k]=V;}for(const [k,V]of Object.entries(R)){if(['1','2','2s','3','V','R'].includes(k))rows['R'+k]=V;}tables.push({e,rows});}return tables;}
const poses=[];examine(rhombus,5,p=>poses.push(p));let ordinary=0;
for(const p of poses.filter(p=>p.rows.length===1))for(const {rows} of chartTables(p)){
 ordinary++;if(rows.RV?.length)throw Error("ordinary rhombus-angle pair");if(!rows.TV?.length)throw Error("missing T-angle row");
}
const calibrated=(()=>{
const palette=[4,9,19,39,49],Q=(x,y)=>x*x+x*y+y*y,mod=x=>(x%5+5)%5;
function markedPairRows(){
 const rows={};
 for(const [kind,S] of [["T",[[0,0],[5,0],[0,5]]],["R",[[0,0],[5,0],[0,5],[5,5]]]]){
  const by=new Map();for(const a of palette)for(const b of palette)for(const c of palette){
   const u=a+25-b,v=a+25-c,X=2*u-v,Y=2*v-u;if(Q(X,Y)!==225*a)continue;
   if(X%15||Y%15)throw Error("nonintegral calibrated pin");const x=X/15,y=Y/15;
   const levels=S.map(([i,j])=>Q(x-i,y-j));if(levels.some(z=>!palette.includes(z)))continue;
   const key=mod(x)+5*mod(y);if(!by.has(key))by.set(key,[]);by.get(key).push({x,y,levels});
  }
  for(const G of by.values())for(let mask=1;mask<(1<<G.length);mask++){
   const sites=G.filter((_,i)=>mask>>i&1),w=sites.length,ds=sites.flatMap((v,i)=>sites.slice(0,i).map(p=>Q(v.x-p.x,v.y-p.y)));
   const short=ds.filter(z=>z===25).length,types=[String(w)];
   if(w===2&&short===1)types.push("2s");if(w===3&&short===3)types.push("T");
   if(w===3&&short===2&&ds.includes(75))types.push("V");
   if(w===4&&short===5&&ds.includes(75))types.push("R");
   const v=palette.map(h=>sites.reduce((a,p)=>a+p.levels.filter(z=>z===h).length,0));
   for(const t of types){const key=kind+t;(rows[key]??=new Map()).set(v.join(","),v);}
  }
 }
 return Object.fromEntries(Object.entries(rows).map(([k,V])=>[k,[...V.values()]]));
}

 return markedPairRows();
})();
if(ordinary!==120||calibrated.RV?.length||calibrated.TV?.length!==2)throw Error("calibrated rhombus-angle census");
console.log(JSON.stringify({ordinaryCharts:ordinary,ordinaryRV:0,calibratedRV:0,calibratedTV:calibrated.TV}));
