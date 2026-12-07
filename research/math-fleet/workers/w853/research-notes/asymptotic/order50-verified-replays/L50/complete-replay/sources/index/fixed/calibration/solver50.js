"use strict";
function factory(n,A,derived,priced,engine){
 const {moduleOf:mod}=engine,K=engine.assemble(n,A,derived),{runtime,tag}=K,lowAssets=A.low;
 const E0=runtime({sources:K.std,data:K.data}),E1=runtime({sources:K.advanced,data:{...K.data,'small-moment-rows51.json':priced.row}});
 const profile=JSON.parse(lowAssets['profile.json']),shape=mod(lowAssets['interpolation-shape.js']),Q=K.data['../../arithmetic/natural-normalized-21-169.json'].rows.find(r=>r.order===n),goal=BigInt(Q.normalizedUpper);
 const refl=mod(lowAssets['reflected-cell51.js'].replace('loss=centralSmall?q(49,400):q(1,4);','loss=n%2n?(centralSmall?q(49,400):q(1,4)):q(0);'));
 const old=JSON.parse(lowAssets['source-and-inputs.json']),prior=A.previous||{},priorHigh=n===53&&prior['first-53-data/primary-high.json']?JSON.parse(prior['first-53-data/primary-high.json']):{},priorPlain=n===54&&prior['first-54-data/plain-prices.json']?JSON.parse(prior['first-54-data/plain-prices.json']):{};
 const getScale=mod(lowAssets['weighted-orphan-cut.js'].replace('module.exports={verify};','module.exports={verify,approximate};')).approximate;
 const physical=getScale(n);
 function central(L,y){if(n%2===0)return false;let r=0;while((r+1)*(r+2)<=L)r++;const c=(n-1)/2;
  let peak=0n;for(let i=0;i<n;i++)if(i!==c){const x=physical[i]*physical[c]*BigInt(Math.min(n-1,Math.abs(i-c)+r));if(x>peak)peak=x;}
  // On exact energy L, a distance changes by at most r. The natural-scale
  // enclosure is (1+10^-6) times the nominal scale. vmax bounds each endpoint ratio.
  const [a,b]=y.vmax;return 20n*peak*1000001n**2n*a*a<=BigInt(n*n)*10n**30n*b*b;
 }
 const memo=new Map;function site(L){const c=Math.ceil(1000*L/n**2);if(!memo.has(c))memo.set(c,shape.verify(profile,n,c));return memo.get(c);}
 function start(L){
  const E=L<=96?E1:E0;
  const early=n===50?L>=44&&L<=80:n===53?L>=56&&L<=74:n===54?L>=54&&L<=72:n===55?L>=56&&L<=74:n===56?L>=64&&L<=76:L>=70&&L<=82;
  const archived=(priorHigh[L]&&priorHigh[L].r)||priorPlain[L];
  let price;
  if(early)price=E.get('past-assignment').table(n,L,priced.gram);
  else if(!archived&&L>96)price={n,L,disabled:true};
  else if(!archived||A.reprice){price=E.get('primitive-assignment').table(n,L,priced.gram);if(archived){for(const field of ['n','L','unit','shifts','profiles','values'])if(JSON.stringify(price[field])!==JSON.stringify(archived[field]))throw Error('historical primitive price discrepancy '+n+'/'+L+'/'+field);}}
  else price=archived;
  if(price.n!==n||price.L!==L)throw Error('misassigned price');
  E.data['primitive-price-'+L+'.json']=price;
  const raw=site(L),m=E.get('medium-primitive-54'),q=m.q,Q=q(L,n*n),ss=[1700,2000,2400,2900,3500,4200,4800,5400].filter(x=>x*n*n<=100000*L).at(-1);
  const z=E.data['variance-'+tag+'-'+ss+'.json'];if(!z)throw Error('missing source variance grid');
  const v=z.rows.find(r=>r.n===n),w=z.jointRows.find(r=>r.n===n);
  if(!v||!w||v.qlo*n*n>100000*L||v.qhi*n*n<100000*L||v.unit!==1000000||v.unit!==w.unit||v.maxVariance!==w.maxVariance||v.breaks.join(',')!==w.breaks.join(','))throw Error('conditional-price coverage');
  return {E,m,q,Q,raw,v,w,price};
 }
 function local(L){
  if(n===53&&56<=L&&L<=70)return JSON.parse(prior['first-53-data/priced-local-'+L+'.json']);
  if(n===53&&(L===72||L===74))return JSON.parse(prior['first-53-data/local-72-74.json'])['local-'+L];
  if(n===54&&L===62)return JSON.parse(prior['first-54-data/dense-62.json']);
  if(n===54&&50<=L&&L<=72)return JSON.parse(prior['first-54-data/local.json']).find(v=>v.L===L);
  if(n===55&&prior['first-55-data/55-'+L+'.json']){const r=JSON.parse(prior['first-55-data/55-'+L+'.json']);if(r.w)return r.w;}
  const E=runtime({sources:K.std,data:K.data});E.call('prepare-small-order',n);return E.call('local-failure-thresholds',n,L);
 }
 function thresholds(L,row){
  const {E,raw}=start(L);E.data['inputs-58-60.json'].mediumShape=raw;
  E.data['priced-local-'+L+'.json']=row;const original=old.sources['threshold-grid.js'];
  E.sources['current-thresholds.js']=original.replace('const n=52','const n='+n).replaceAll('variance-52-52-','variance-'+tag+'-').replace('G=1193186062639n','G='+goal+'n').replace('A=P.rows[0],B=P.jointRows[0]','A=P.rows.find(r=>r.n===n),B=P.jointRows.find(r=>r.n===n)').replace('.rows[0].maxVariance','.rows.find(r=>r.n==='+n+').maxVariance');
  return E.call('current-thresholds',L);
 }
 function direct(L,loRaw=0,refine=true){
  const {E,m,q,Q,raw,v,w}=start(L);let best=Infinity,missing=[],cells=[],fine=null;
  function cell(a,b,rg,jg){let h=0,method=null;
   for(const d of [11,12,13,14,10,9,8]){
    const y=m.cell(n,d,q(raw.minimumRawOverlap,1e9),Q,Q,q(a,1e6),q(b,1e6),q(rg,1e6),q(jg,1e6)),z=Number(y.endpoint[0]*10000000n/y.endpoint[1]);
    if(!Number.isSafeInteger(z))throw Error('unsafe integer floor');if(z>h){h=z;method=d;}
    {const use=L<=priced.lag.upper?priced.lag:{...priced.lag,shifts:[]};let bnd=refl.bound(use,L,a,b,y,false);let type=L<=priced.lag.upper?'reflection':'range-free-reflection';if(A.centralRescue&&BigInt(Math.max(h,bnd))*100000n<=goal&&central(L,y)){const c=refl.bound(use,L,a,b,y,true);if(c>bnd){bnd=c;type='central-projection';}}if(bnd>h){h=bnd;method=type;}}
    if(BigInt(h)*100000n>goal)break;
   }return [a,b,h,method,BigInt(h)*100000n>goal];
  }
  for(let j=1;j<v.breaks.length;j++){const a=Math.max(loRaw,v.breaks[j-1]*10000),b=Math.min(v.maxVariance,v.breaks[j]*10000);if(a>=b)continue;
   const z=cell(a,b,v.raw[j],w.raw[j]);if(z[4]||!refine){cells.push(z);continue;}
   if(!fine){const grid=Array.from({length:281},(_,i)=>i/4);fine=[E.get('lattice-raw-price').pricesForVariance(n,L,grid),E.get('lattice-joint-price').pricesForVariance(n,L,grid)];}
   for(let k=1;k<fine[0].breaks.length;k++){const l=Math.max(a,fine[0].breaks[k-1]*10000),h=Math.min(b,fine[0].breaks[k]*10000);if(l<h)cells.push(cell(l,h,Math.max(v.raw[j],fine[0].raw[k]),Math.max(w.raw[j],fine[1].raw[k])));}
  }let at=loRaw;for(const r of cells){if(r[0]!==at||r[1]<=at)throw Error('broken variance cover');at=r[1];best=Math.min(best,r[2]);if(!r[4])missing.push(r);}
  if(at!==v.maxVariance)throw Error('incomplete cover');return {n,L,loRaw,max:at,lower:best,goal:String(goal),missing,cells};
 }
 function low(L){const row=local(L);if(row.n!==n||row.L!==L)throw Error('local scope');
  if(!row.failures.length)return {n,L,method:'local'};
  if(n===53&&56<=L&&L<=70){const cuts=thresholds(L,row),oldCuts=JSON.parse(prior['first-53-data/cuts-'+L+'.json']).filter(x=>!x[6]);
   const inc=cuts.filter(t=>!t[6]).map(([a,b,g,h,x,y])=>oldCuts.findIndex(([c,d,i,j,f,z])=>a>=c&&b<=d&&g<=i&&h<=j&&x<=f&&y<=z));
   return {n,L,method:'containment',cuts,inc,covered:inc.every(v=>v>=0)};
  }
  return direct(L,Math.min(...row.failures.map(v=>v.rawMinimum)),true);
 }
 return {low,direct,thresholds,local};
}
module.exports={factory};
