'use strict';
const {S,int,plus,neg,minus,times,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {zmul,zbar,square,divide,dist}=require('./six-higher-model-one-real-intervals.js');
const {coloring}=require('./five-high-models/real-hosts.js');
const sub=(p,q)=>p.map((x,i)=>minus(x,q[i])),dot=(p,q)=>plus(times(p[0],q[0]),times(p[1],q[1])),scale=(p,t)=>p.map(x=>times(x,t)),det=(p,q)=>minus(times(p[0],q[1]),times(p[1],q[0])),div=(p,q)=>q[0]>0n?divide(p,q):q[1]<0n?neg(divide(p,neg(q))):null;
const meet=(a,b)=>[a[0]>b[0]?a[0]:b[0],a[1]<b[1]?a[1]:b[1]],O=[int(1),int(0)],uniform=[0n,36n*S];
function geometryAP(id,T){const ca=frac(T,2n),si=radical(minus(int(1),square(ca))),U=[ca,si],pow=(u,k)=>{if(k<0)return zbar(pow(u,-k));let p=O;while(k--)p=zmul(p,u);return p;};
 return (V,bank,ids)=>{const at=q=>zmul(pow(U,q[0]),pow(V,q[1])),pins=bank.pins.map(at),H=bank.H.map(q=>dist(O,at(q))),pts=[];
 function accept(p,known,force,axis=0){const D=pins.map(q=>dist(p,q));if(known.some(([i,h])=>!over(D[i],H[h])))return;let f=uniform;if(force!==null)f=meet(f,D[force]);for(const v of D)if(!H.some(y=>over(v,y)))f=meet(f,v);if(f[0]<=f[1])pts.push({p,f,axis});}
 function axial(ax,gs,skip,a,b,axis=0){const pair=ax.pairs[0],v=sub(pins[pair[1]],pins[pair[0]]),direction=[neg(v[1]),v[0]],first=[0,1,2].filter(k=>k!==skip),i=gs[first[0]],j=gs[first[1]],den=twice(dot(direction,sub(pins[j],pins[i]))),t=div(minus(H[a],H[b]),den);if(!t)return false;accept(scale(direction,t),[[i,a],[j,b]],skip===2?null:gs[skip],axis);return true;}
 for(const i of ids){const w=bank.records[i].word;if(w[0]==='axis'){const [,k,skip,a,b]=w,ax=bank.activeAxes[k];if(!axial(ax,ax.groups,skip,a,b))return {};continue;}
 const [,skip,ka,kb,kc]=w,ix=[0,1,2,3].filter(k=>k!==skip),[a,b,c]=ix,L=sub(pins[b],pins[a]),M=sub(pins[c],pins[a]),den=det(L,M),d=frac(minus(H[ka],H[kb]),2n),e=frac(minus(H[ka],H[kc]),2n),x=div(minus(times(d,M[1]),times(e,L[1])),den),y=div(minus(times(e,L[0]),times(d,M[0])),den);if(!x||!y)return {};accept([x,y],[[a,ka],[b,kb],[c,kc]],skip===3?null:skip);}
 const outside=coloring(pts,H,[]);if(outside<8)return {upper:outside+4};const groups=[];for(let j=0;j<5;j++)if(!groups.some(k=>bank.pins[k].every((x,l)=>x+bank.pins[j][l]===bank.central.q[l])))groups.push(j);if(groups.length!==3)throw Error('three exceptional projection levels');
 for(let skip=0;skip<3;skip++)for(let a=0;a<7;a++)for(let b=0;b<7;b++)if(a!==b&&!axial(bank.central,groups,skip,a,b,1))return {};
 return {upper:Math.min(outside+4,coloring(pts,H,[1])+1)};};}
function gradeRows(id,hosts,fields,maxDepth=32){const {physicalBatch}=require('./five-high-models/physical-intervals.js'),{fiveSevenObservers}=require('./five-circular-seven-two-parameter-observers.js'),{modelZeroPencil}=require('./high-model-zero/pencil.js'),bank=fiveSevenObservers(id,modelZeroPencil,require('./five-circular-high-direct-tori.js'));
 const rows=fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(q=>q.atoms.length||q.wild.length>=8)}));return physicalBatch(id,hosts.map(q=>({realBoxes:q.realRoots.map(t=>t.join(','))})),rows,maxDepth,{bank,min:8,geometry:geometryAP});}
module.exports={geometryAP,gradeRows};