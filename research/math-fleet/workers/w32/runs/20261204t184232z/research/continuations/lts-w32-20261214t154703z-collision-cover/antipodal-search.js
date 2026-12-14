const fs = require('fs');
function experiment(cases){
 const gcd=(a,b)=>b?gcd(b,a%b):a, norm=(x,y)=>x*x-x*y+y*y;
 const neg=a=>[-a[0],-a[1]], key=a=>a.join(","), canonical=a=>a[0]>0||a[0]===0&&a[1]>0?a:neg(a);
 function inspect(A,ps,R2){
  let B=A.map(neg),labels=new Map(),div=ps.map(()=>0),pins=[],checks=0;
  if(new Set(A.concat(B).map(key)).size!==2*A.length)throw Error("disjoint");
  for(let a of A){let set=new Set();for(let b of B){let x=BigInt(a[0])-BigInt(b[0]),y=BigInt(a[1])-BigInt(b[1]),q=((2n*x-y)**2n+3n*y*y)/4n;let L=norm(Number(x),Number(y));if(q!==BigInt(L)||q<=0n)throw Error("norm");labels.set(L,(labels.get(L)||0)+1);set.add(L);for(let j=0;j<ps.length;j++)if(L%ps[j]===0)div[j]++;checks++}pins.push(set.size)}
  for(let a of A){if(norm(...a)>R2)throw Error("radius");for(let p of ps)if(norm(...a)%p!==0)throw Error("eligibility")}
  let palette=[...labels.keys()].sort((a,b)=>a-b);return {A,B,K:palette.length,palette,primitive:palette.reduce(gcd),dividing:div,maxPinned:Math.max(...pins),radial:new Set(A.map(a=>norm(...a))).size,checks,maxR2:Math.max(...A.map(a=>norm(...a)))}
 }
 const out=[];
 for(let c of cases){let {n,ps,R2,seed}=c;let U=[...new Map(["start","control","union","lowOverlap"].flatMap(k=>c[k].A.concat(c[k].B)).filter(a=>a[0]||a[1]).map(a=>[key(canonical(a)),canonical(a)])).values()];if(U.length<n)throw Error("not enough antipodes");
  let state=seed+182;const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
  U.sort((a,b)=>norm(...a)-norm(...b)||a[0]-b[0]||a[1]-b[1]);
  let best=null,starts=[];
  for(let trial=0;trial<3;trial++){
   let order=U.map((_,i)=>i);
   if(trial)for(let i=order.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]]}
   let C=order.slice(0,n).map(i=>[i,rand()<.5?1:-1]),used=new Set(C.map(x=>x[0])),ledger=new Map(),div=ps.map(()=>0);
   const xy=([i,s])=>U[i].map(x=>s*x), val=(a,b)=>{let x=xy(a),y=xy(b);return norm(x[0]+y[0],x[1]+y[1])};
   function update(a,b,s){let l=val(a,b);if(!l)throw Error("zero");let q=(ledger.get(l)||0)+s;if(q<0)throw Error("negative");if(q)ledger.set(l,q);else ledger.delete(l);for(let j=0;j<ps.length;j++)if(l%ps[j]===0)div[j]+=s}
   for(let i=0;i<n;i++)for(let j=i;j<n;j++)update(C[i],C[j],1);
   const ok=()=>div.every(x=>x>0&&x<n*(n+1)/2);
   if(!ok()){starts.push({trial,skipped:true});continue}
   let initial=inspect(C.map(xy),ps,R2);let bestK=ledger.size,bestC=C.map(x=>x.slice()),accepted=0;
   const steps=5000;
   function change(i,x){let prev=C[i];for(let j=0;j<n;j++)if(i!==j)update(prev,C[j],-1);update(prev,prev,-1);C[i]=x;for(let j=0;j<n;j++)if(i!==j)update(x,C[j],1);update(x,x,1);return prev}
   for(let t=0;t<steps;t++){let i=Math.floor(rand()*n),old=C[i],flip=rand()<.42,newidx=flip?old[0]:Math.floor(rand()*U.length);if(!flip&&used.has(newidx))continue;let x=[newidx,flip?-old[1]:rand()<.5?1:-1],before=ledger.size;change(i,x);let after=ledger.size;
    if(ok()&&(after<=before||rand()<Math.exp((before-after)/(1.8*(1-t/steps)+.06)))){used.delete(old[0]);used.add(newidx);accepted++;if(after<bestK){bestK=after;bestC=C.map(x=>x.slice())}}else change(i,old)
   }
   let z=inspect(bestC.map(xy),ps,R2);if(z.K!==bestK)throw Error("ledger mismatch");starts.push({trial,initialK:initial.K,finalK:z.K,accepted,steps});if(z.primitive===1&&(!best||z.K<best.K))best=z;
  }
  out.push({n,ps,R2,seed,pool:U.length,controlK:c.control.K,priorK:Math.min(c.union.K,c.lowOverlap.K,c.control.K),starts,best});
 }
 return out;
}
const cases=process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,'utf8'))); console.log(JSON.stringify(experiment(cases),null,2));
