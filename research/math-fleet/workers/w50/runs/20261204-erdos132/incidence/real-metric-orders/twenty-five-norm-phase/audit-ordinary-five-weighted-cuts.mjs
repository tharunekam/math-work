// Exhaust the rational offsets and every exceptional root in the ordinary five-distance bank.
import {examine,rhombus} from "./triangle-frame-constraints.mjs";
import {chart,L,Q,gcd,ca,norm,sub,add,checked} from "./ordinary-five-palette-frequency.mjs";
import {catalogues} from "./ordinary-five-weighted-cuts.mjs";
function bankStats(r,exception,withFourth){const {P}=r;let pts=[],den=3*L,mod5=x=>(x%5+5)%5;
if(exception){const v=exception.split(',').map(Number),g=gcd(v[0],v[1]),p=-v[0]/g,q=v[1]/g,val=(u)=>u[0]*q*q+u[1]*p*q+u[2]*p*p;
 const actual=P.map(val),l=L*q;for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){const a=actual[i],u=a+l*l-actual[j],v=a+l*l-actual[k],X=2*u-v,Y=2*v-u;if(Q(X,Y)!==checked(9*l*l*a))continue;
 // All numerators are divisible by q: candidate coordinates are affine in parameter.
 if(X%q||Y%q)throw Error('nonaffine pin');pts.push({x:X/q,y:Y/q,k:mod5(X/q)+','+mod5(Y/q),v:[i,j,k]});}den=3*L*q;if(withFourth){pts=pts.filter(p=>{const [i,j,k]=p.v,w=actual.indexOf(actual[j]+actual[k]-actual[i]+l*l);if(w<0)return false;p.v.push(w);return true;});}
}else for(const p of r.points)pts.push({x:p.x[0],y:p.y[0],s:[p.x[1],p.y[1]],k:mod5(p.x[1])+','+mod5(p.y[1]),v:[...p.r]});
if(!exception&&withFourth)pts=pts.filter(p=>{const [i,j,k]=p.v,w=P.findIndex(d=>d.join(',')===add(sub(add(P[j],P[k]),P[i]),ca).join(','));if(w<0)return false;p.v.push(w);return true;});
const by={};for(const p of pts)(by[p.k]??=[]).push(p);const out={};for(const G of Object.values(by)){if(!exception&&new Set(G.map(p=>p.s.join(','))).size!==1)throw Error('nonconstant group');for(let mask=1;mask<1<<G.length;mask++){const vv=G.filter((_,i)=>mask>>i&1),w=vv.length,df=vv.flatMap((v,i)=>vv.slice(0,i).map(u=>Q(v.x-u.x,v.y-u.y))),f=Array(5).fill(0);for(const p of vv)for(const j of p.v)f[j]++;const rr=(L*den)**2;const typ=w===2&&df[0]===rr?"2s":w===3&&df.every(d=>d===rr)?'T':w===4&&df.every(d=>d===rr||d===3*rr)&&df.filter(d=>d===rr).length===5?'R':null;for(const k of [String(w),...(typ?[typ]:[])]){(out[k]??=new Map()).set(f.join(","),f);}}}return Object.fromEntries(Object.entries(out).map(([k,V])=>[k,[...V.values()]]));}

function chartTables(p){const r=chart(p),exceptions=new Set(Object.keys(r.others));for(const pin of r.points){const [i,j,k]=pin.r,fourth=add(sub(add(r.P[j],r.P[k]),r.P[i]),ca);for(const d of r.P){const e=norm(sub(fourth,d)),v=e.findLastIndex(x=>x!==0);if(v>=0&&e[v]%5===0)exceptions.add(e.join(','));}}
 const tables=[];for(const e of [null,...exceptions]){if(e&&+e.split(',')[2]!==0)throw Error("nonlinear exception");const T=bankStats(r,e,false),R=bankStats(r,e,true),rows={};for(const [k,V] of Object.entries(T)){if(['1','2','2s','3','T','R'].includes(k))rows['T'+k]=V;}for(const [k,V]of Object.entries(R)){if(['1','2','2s','3','R'].includes(k))rows['R'+k]=V;}tables.push({e,rows});}return tables;}
function canonical(table){const names=Object.keys(table).sort();let best;function perm(p){if(p.length<5){for(let i=0;i<5;i++)if(!p.includes(i))perm([...p,i]);return;}const key=JSON.stringify(Object.fromEntries(names.map(k=>[k,table[k].map(v=>p.map(i=>v[i])).sort()])));if(best===undefined||key<best)best=key;}perm([]);return best;}
const chartCounts=new Map();let generic=0,exceptional=0;
examine(rhombus,5,p=>{
 if(p.rows.length!==1)return;
 for(const {e,rows} of chartTables(p)){
  if(e)exceptional++;else generic++;
  const key=canonical(rows);
  chartCounts.set(key,(chartCounts.get(key)||0)+1);
 }
});
if(chartCounts.size!==3||generic!==72||exceptional!==48)throw Error("unexpected pose families");
for(const {count,rows} of catalogues){
 if(chartCounts.get(JSON.stringify(rows))!==count)throw Error("catalogue mismatch");
 const bounds={TT:1,TR:1,T1:1,T2:2,T2s:1,T3:2,R1:1,R2:1,R2s:1,R3:1};
 if(![0,1,2,3,4].some(j=>Object.entries(bounds).every(([k,v])=>rows[k].every(r=>r[j]<=v))))throw Error("thin hue");
}
console.log(JSON.stringify({generic,exceptional,counts:catalogues.map(v=>v.count),verified:true}));
