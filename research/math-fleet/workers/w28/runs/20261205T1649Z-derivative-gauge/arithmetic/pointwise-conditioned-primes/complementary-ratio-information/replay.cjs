'use strict'
// node replay.cjs. The finite analog has no primes above Y.
const all=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
function H(out){let v=0;for(const z of out.values())if(z>0)v-=z*Math.log(z);return v}
function run(Y,B){
 const ps=all.filter(p=>p<=Y),L=Math.log(Y),n=1<<ps.length,band=ps.map(p=>p>Y**0.70&&p<=Y**0.95)
 const vals=[],table=new Map();let z=0n,checks=0
 for(let i=0;i<n;i++){
  let a=1n,b=1n,w=1n,c=0,comp=0,pmin=Infinity,V=0
  for(let j=0;j<ps.length;j++){const p=ps[j];if(i&(1<<j)){a*=BigInt(p-1);b*=BigInt(p);if(band[j]){c++;pmin=Math.min(pmin,p)}else {comp|=1<<j;V+=-Math.log1p(-1/p)}}else w*=BigInt(p-1)}
  if(5n*a<=3n*b||5n*BigInt(Y)*a>=(3n*BigInt(Y)+5n)*b)continue
  z+=w;const t=c?Math.floor(B*Math.log(pmin)):-1
  if(c){const v=-Math.log(0.6)-V,upper=c/(1-1/pmin)+pmin/(0.6*Y)
   if(pmin*v<1-1e-10||pmin*v>upper+1e-10)throw Error('individual sum enclosure')
   checks++
  }
  vals.push([comp,t,w])
 }
 const pt=new Map(),pv=new Map(),jnt=new Map()
 const inc=(m,k,d)=>m.set(k,(m.get(k)||0)+d)
 for(const [v,t,w] of vals){const mass=Number(w)/Number(z);inc(pt,t,mass);inc(pv,v,mass);inc(jnt,v+','+t,mass);if(!table.has(v))table.set(v,new Map());inc(table.get(v),t,mass)}
 let cond=0;for(const [v,row] of table){const s=pv.get(v),out=new Map([...row].map(([t,n])=>[t,n/s]));cond+=s*H(out)}
 const mutual=H(pt)+H(pv)-H(jnt);if(Math.abs(H(pt)-cond-mutual)>1e-9||mutual< -1e-10)throw Error('information identity')
 const round=e=>+e.toFixed(8)
 return {Y,B,upper_primes:ps.filter((p,j)=>band[j]),actual_masks:vals.length,nonempty_mask_checks:checks,P_nonempty:round(1-(pt.get(-1)||0)),H_T:round(H(pt)),H_T_given_V:round(cond),I_T_V:round(mutual),dyad_support:pt.size}
}
console.log(JSON.stringify([31,43,47].flatMap(y=>[1,4,16].map(b=>run(y,b))),null,2))
