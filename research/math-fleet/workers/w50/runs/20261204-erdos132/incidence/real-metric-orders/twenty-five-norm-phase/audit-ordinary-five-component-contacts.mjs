// Classify the oriented residue contacts for every generic and exceptional ordinary five-palette.
import {examine,rhombus} from "./triangle-frame-constraints.mjs";
import {chart,L,Q,gcd,ca,norm,sub,add,checked} from "./ordinary-five-palette-frequency.mjs";
import {tables} from "./ordinary-five-component-contacts.mjs";
const mod=x=>(x%5+5)%5;
function rotate([x,y],k){for(let i=0;i<k;i++)[x,y]=[-y,x+y];return [x,y];}
function keyShape(S){const M=S.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]),[x,y]=M[0];return M.map(p=>[p[0]-x,p[1]-y].join(',')).join(';');}
const basic=[[[0,0],[1,0],[0,1]],[[0,0],[1,0],[0,1],[1,1]]];
const keys=[...Array.from({length:2},(_,i)=>keyShape(basic[0].map(p=>rotate(p,i)))),...Array.from({length:3},(_,i)=>keyShape(basic[1].map(p=>rotate(p,i))))];
function shapeType(S){return keys.indexOf(keyShape(S));}
const rotType=(i,k)=>i<2?(i+k)%2:2+(i-2+k)%3;
function contactsTable(r,e){
 const tab=Array.from({length:5},()=>new Uint8Array(25));
 for(const [i,four] of [[0,false],[2,true]])for(const [digit,j] of bankContacts(r,e,four))for(let k=0;k<6;k++){
  const a=rotate(digit,k),d=mod(a[0]+3*a[1])+5*mod(a[1]);
  tab[rotType(i,k)][d]|=1<<rotType(j,k);
 }
 return tab.map(r=>Array.from(r));
}function bankContacts(r,exception,withFourth){const {P}=r;let pts=[],den=3*L,mod5=x=>(x%5+5)%5;
if(exception){const v=exception.split(',').map(Number),g=gcd(v[0],v[1]),p=-v[0]/g,q=v[1]/g,val=(u)=>u[0]*q*q+u[1]*p*q+u[2]*p*p;
 const actual=P.map(val),l=L*q;for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){const a=actual[i],u=a+l*l-actual[j],v=a+l*l-actual[k],X=2*u-v,Y=2*v-u;if(Q(X,Y)!==checked(9*l*l*a))continue;
 // All numerators are divisible by q: candidate coordinates are affine in parameter.
 if(X%q||Y%q)throw Error('nonaffine pin');pts.push({x:X/q,y:Y/q,k:mod5(X/q)+','+mod5(Y/q),v:[i,j,k]});}den=3*L*q;if(withFourth){pts=pts.filter(p=>{const [i,j,k]=p.v,w=actual.indexOf(actual[j]+actual[k]-actual[i]+l*l);if(w<0)return false;p.v.push(w);return true;});}
}else for(const p of r.points)pts.push({x:p.x[0],y:p.y[0],s:[p.x[1],p.y[1]],k:mod5(p.x[1])+','+mod5(p.y[1]),v:[...p.r]});
if(!exception&&withFourth)pts=pts.filter(p=>{const [i,j,k]=p.v,w=P.findIndex(d=>d.join(',')===add(sub(add(P[j],P[k]),P[i]),ca).join(','));if(w<0)return false;p.v.push(w);return true;});
const by={};for(const p of pts)(by[p.k]??=[]).push(p);
const rows=[];for(const [digit,G] of Object.entries(by)){
 if(!exception&&new Set(G.map(p=>p.s.join(','))).size!==1)throw Error('nonconstant group');
 for(let mask=1;mask<1<<G.length;mask++){
  const sites=G.filter((_,i)=>mask>>i&1);
  if(sites.length!==3&&sites.length!==4)continue;
  const offsets=sites.map(p=>[(p.x-sites[0].x)/(L*den),(p.y-sites[0].y)/(L*den)]);
  const distances=sites.flatMap((a,i)=>sites.slice(0,i).map(b=>Q(a.x-b.x,a.y-b.y)));
  const short=(L*den)**2;
  const isT=sites.length===3&&distances.every(z=>z===short);
  const isR=sites.length===4&&distances.filter(z=>z===short).length===5&&distances.includes(3*short);
  if(!isT&&!isR)continue;
  if(offsets.some(u=>u.some(v=>!Number.isInteger(v))))throw Error("nonaxial marked shape");
  const target=shapeType(offsets);if(target<0)throw Error("unknown marked orientation");
  rows.push([digit.split(',').map(Number),target]);
 }
}
return rows;
}
function allRules(poses){
 const by=new Map();for(const p of poses.filter(p=>p.rows.length===1)){
  const r=chart(p),ex=new Set(Object.keys(r.others));for(const pin of r.points){const [i,j,k]=pin.r,fourth=add(sub(add(r.P[j],r.P[k]),r.P[i]),ca);for(const d of r.P){const e=norm(sub(fourth,d)),v=e.findLastIndex(x=>x!==0);if(v>=0&&e[v]%5===0)ex.add(e.join(','));}}
  for(const e of [null,...ex]){const tab=contactsTable(r,e),key=JSON.stringify(tab);by.set(key,(by.get(key)||0)+1);}
 }
 return [...by].map(([key,count])=>({tab:JSON.parse(key),count}));
}
const mod5=x=>(x%5+5)%5,norm5=i=>mod5((i%5)**2+2*((i/5|0)**2)),perms=[];
for(const t of [[0,1],[1,0]])for(let a=2;a<5;a++)for(let b=2;b<5;b++)if(a!==b)perms.push([...t,a,b,9-a-b]);
function mappedRules(catalogues,h){
 const all=new Map();
 const digits=Array.from({length:24},(_,i)=>i+1).filter(d=>norm5(d)===h);
 for(const {tab} of catalogues){
  const d0=tab[0].findIndex(v=>v!==0),original=norm5(d0);
  for(let z=1;z<25;z++)if(mod5(norm5(z)*h)===original)for(const sign of [1,-1]){
   const u=z%5,v=z/5|0,indices=digits.map(d=>{const x=d%5,y=sign*(d/5|0);return mod5(u*x-2*v*y)+5*mod5(v*x+u*y);});
   let best,bestRows;
   for(const p of perms){const rows=p.map(i=>indices.map(d=>p.reduce((mask,j,k)=>mask+((tab[i][d]>>j&1)<<k),0)));
    const key=JSON.stringify(rows);if(best===undefined||key<best){best=key;bestRows=rows;}
   }all.set(best,bestRows);
  }
 }
 return {digits,models:[...all.values()]};
}
const poses=[];examine(rhombus,5,p=>poses.push(p));const charts=allRules(poses);
for(const {tab} of charts)for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let d=0;d<25;d++){
 const opposite=mod5(-d%5)+5*mod5(-(d/5|0));
 if(Boolean(tab[i][d]&1<<j)!==Boolean(tab[j][opposite]&1<<i))throw Error("asymmetric directed contacts");
}
for(let h=1;h<=4;h++)if(JSON.stringify(mappedRules(charts,h))!==JSON.stringify(tables[h-1]))throw Error("orientation model mismatch");
const counts=charts.map(c=>c.count).sort((a,b)=>a-b);if(counts.join()!=="8,16,16,16,16,48")throw Error("catalogue multiplicity");
console.log(JSON.stringify({chartMultiplicities:counts,orientationTablesPerNorm:tables.map(c=>c.models.length)}));
