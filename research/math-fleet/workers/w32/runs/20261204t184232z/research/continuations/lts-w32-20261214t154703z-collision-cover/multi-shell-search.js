const fs=require('fs');
function multiShell(input){
 const N=(x,y)=>x*x-x*y+y*y, gcd=(a,b)=>b?gcd(b,a%b):a;
 let output=[];
 for(const c of input.filter(c=>c.best&&c.n>=32&&c.seed%100===84)){
  let base=c.best.A.map(a=>a.map(BigInt)), P=N(...base[0]),n=c.n;
  if(base.some(a=>N(...a)!==P))throw Error("not same shell");
  for(let h of [2,4,8]){
   if(n%h)continue;
   let state=c.seed+1820+h,rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296},quota=n/h;
   const vec=(s,[i,sign])=>base[i].map(x=>BigInt(s+1)*BigInt(sign)*x);
   const L=(s,a,t,b)=>{let x=vec(s,a),y=vec(t,b);return N(x[0]+y[0],x[1]+y[1])};
   function inspect(C){
    let A=C.flatMap((r,s)=>r.map(a=>vec(s,a))), B=A.map(a=>a.map(x=>-x)),labs=new Set(),by=new Map(),div=c.ps.map(()=>0),pin=new Set(),g=0n;
    if(A.length!==n||new Set(A.concat(B).map(a=>a.join(","))).size!==2*n)throw Error("shape");
    let pairs=0;
    for(let i=0;i<n;i++){let labels=new Set();for(let j=0;j<n;j++){let x=A[i][0]-B[j][0],y=A[i][1]-B[j][1],q=((2n*x-y)**2n+3n*y*y)/4n;if(q!==N(x,y)||q<=0n)throw Error("label");g=gcd(g,q);labs.add(q);labels.add(q);let u=Math.floor(i/quota),v=Math.floor(j/quota),key=[u,v].sort((a,b)=>a-b).join(",");if(!by.has(key))by.set(key,new Set());by.get(key).add(q);for(let k=0;k<c.ps.length;k++)if(q%BigInt(c.ps[k])===0n)div[k]++;pairs++}pin.add(labels.size)}
    let sum=[...by.values()].reduce((s,t)=>s+t.size,0);
    return {A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),K:labs.size,palette:[...labs].sort((a,b)=>a<b?-1:a>b?1:0).map(String),sumShellPalettes:sum,crossShellOverlap:sum-labs.size,radial:h,dividing:div,primitive:String(g),minPinned:Math.min(...pin),maxPinned:Math.max(...pin),pairs,R2:String(BigInt(h*h)*P)};
   }
   function shuffled(){let order=base.map((_,i)=>i);for(let i=order.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[order[i],order[j]]=[order[j],order[i]]}return order.slice(0,quota).map(i=>[i,rand()<.5?1:-1])}
   let shared=shuffled(),initials=[Array.from({length:h},()=>shared.map(z=>z.slice())),Array.from({length:h},()=>shuffled())],trials=[];
   for(let mode=0;mode<2;mode++){
    let C=initials[mode],flat=C.flatMap((r,s)=>r.map((a,i)=>({s,i}))),used=C.map(r=>new Set(r.map(z=>z[0]))),ledger=new Map(),d=c.ps.map(()=>0),ps=c.ps.map(BigInt);
    function update(s,a,t,b,k){let q=L(s,a,t,b),r=(ledger.get(q)||0)+k;if(q===0n||r<0)throw Error("ledger");if(r)ledger.set(q,r);else ledger.delete(q);for(let j=0;j<ps.length;j++)if(q%ps[j]===0n)d[j]+=k}
    for(let i=0;i<n;i++)for(let j=i;j<n;j++){let a=flat[i],b=flat[j];update(a.s,C[a.s][a.i],b.s,C[b.s][b.i],1)}
    const ok=()=>d.every(v=>v>0&&v<n*(n+1)/2);
    if(!ok()){trials.push({mode,skipped:true});continue}
    let start=inspect(C),bestK=ledger.size,bestC=C.map(r=>r.map(z=>z.slice())),accepted=0;
    function change(s,i,z){let old=C[s][i];for(let a of flat)if(a.s!==s||a.i!==i)update(s,old,a.s,C[a.s][a.i],-1);update(s,old,s,old,-1);C[s][i]=z;for(let a of flat)if(a.s!==s||a.i!==i)update(s,z,a.s,C[a.s][a.i],1);update(s,z,s,z,1);return old}
    const steps=2000;
    for(let k=0;k<steps;k++){let s=Math.floor(rand()*h),i=Math.floor(rand()*quota),old=C[s][i],flip=rand()<.4,j=flip?old[0]:Math.floor(rand()*base.length);if(!flip&&used[s].has(j))continue;let z=[j,flip?-old[1]:rand()<.5?1:-1],before=ledger.size;change(s,i,z);let after=ledger.size;if(ok()&&(after<=before||rand()<Math.exp((before-after)/(1.4*(1-k/steps)+.05)))){used[s].delete(old[0]);used[s].add(j);accepted++;if(after<bestK){bestK=after;bestC=C.map(r=>r.map(z=>z.slice()))}}else change(s,i,old)}
    let best=inspect(bestC);if(best.K!==bestK)throw Error("ledger replay");trials.push({mode,steps,accepted,start,best});
   }
   output.push({n,h,ps:c.ps,seed:c.seed,baseP:String(P),quota,singleShellK:c.best.K,trials});
  }
 }
 return output;
}
console.log(JSON.stringify(multiShell(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
