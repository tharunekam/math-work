function search(){
 const P=[[5,2,1],[13,3,2],[17,4,1],[101,10,1],[109,10,3],[113,8,7]],q=P.reduce((a,p)=>a*p[0],1),W=[0,3,5,6].flatMap(a=>[0,3,5,6].map(b=>a+8*b)),N=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return Math.abs(a)},mod=(x,p)=>((x%p)+p)%p,key=z=>z.join(","),dist=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2,check=(x,m)=>{if(!x)throw Error(m)};
 let results=[],evaluatedPairs=0;
 for(const [R,h] of [[8,8],[12,16],[16,32]]){
  let choices=[[],[]],n=W.length*h;
  for(let color=0;color<2;color++)for(let w of W){
   let g=P.reduce((a,p,i)=>mul(a,[p[1],w>>i&1?-p[2]:p[2]]),[1,0]),cand=[];
   for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let u=[x,y],nu=N(u);if(nu>R*R||mod(x+y,2)!==color)continue;let bad=P.filter(p=>nu%p[0]===0);if(bad.length>1)continue;let z=mul(g,u);let full=P.findIndex(p=>mod(z[0],p[0])===0&&mod(z[1],p[0])===0);cand.push({u,z,nu,bad:bad.length,full})}
   let masks=[],known=new Set();
   for(let mode=-2;mode<6;mode++){let arr=cand.filter(a=>mode!==-2||a.bad===0).slice();let rank=a=>mode<0?0:a.full===mode?0:1;arr.sort((a,b)=>rank(a)-rank(b)||Math.abs(a.z[1])-Math.abs(b.z[1])||a.nu-b.nu||a.u[0]-b.u[0]||a.u[1]-b.u[1]);if(arr.length<h)continue;let v=arr.slice(0,h).map(a=>a.z),k=v.map(key).sort().join(";");if(!known.has(k)){known.add(k);masks.push({mode,v})}}
   check(masks.length>0&&masks[0].mode===-2,"primitive baseline");choices[color].push(masks);
  }
  let cur=choices.map(c=>c.map(m=>m[0])),counts=new Map(),sets=cur.map(c=>new Set(c.flatMap(m=>m.v.map(key))));check(sets.every(s=>s.size===n),"baseline duplicates");
  const adjust=(v,other,sign)=>{for(let a of v)for(let b of other){let k=dist(a,b),c=(counts.get(k)||0)+sign;if(c<0)throw Error("count");if(c)counts.set(k,c);else counts.delete(k)}evaluatedPairs+=v.length*other.length};
  const flatten=c=>cur[c].flatMap(m=>m.v);
  adjust(flatten(0),flatten(1),1);let baseline=counts.size,attempts=0,accepted=0,rejectedDup=0,trace=[baseline];
  for(let sweep=0;sweep<2;sweep++){let start=counts.size;
   for(let color=0;color<2;color++)for(let i=0;i<W.length;i++){let old=cur[color][i],opp=flatten(1-color),best=old,bestK=counts.size;
    for(let a of old.v)sets[color].delete(key(a));adjust(old.v,opp,-1);
    for(let cand of choices[color][i]){if(cand===old)continue;attempts++;if(cand.v.some(z=>sets[color].has(key(z))||sets[1-color].has(key(z)))){rejectedDup++;continue}adjust(cand.v,opp,1);if(counts.size<bestK){bestK=counts.size;best=cand}adjust(cand.v,opp,-1)}
    adjust(best.v,opp,1);cur[color][i]=best;for(let z of best.v)sets[color].add(key(z));if(best!==old){accepted++;trace.push(bestK)}check(counts.size===bestK,"update");
   }if(counts.size===start)break;
  }
  let full=new Set(),G=0,maxOverlap=0,rowOverlap=0,erased=0,allPins=0,minPin=n;let [a,b]=cur;
  for(let i=0;i<W.length;i++){let row=new Set(),sum=0;
   for(let j=0;j<W.length;j++){let mask=W[i]^W[j],e=P.reduce((a,p,t)=>mask>>t&1?a*p[0]:a,1),local=new Set();for(let x of a[i].v)for(let y of b[j].v){let k=dist(x,y),ea=q/gcd(q,k);check(e%ea===0,"mismatch");if(ea!==e)erased++;check(P.slice(0,3).some(p=>k%p[0]===0)&&P.slice(3).some(p=>k%p[0]===0),"block");G=gcd(G,k);local.add(k);full.add(k);row.add(k)}sum+=local.size}
   let ov=sum-row.size;rowOverlap+=ov;maxOverlap=Math.max(ov,maxOverlap);
  }
  for(let color=0;color<2;color++)for(let x of flatten(color)){let labels=new Set(flatten(1-color).map(y=>dist(x,y)));minPin=Math.min(minPin,labels.size);allPins++}
  check(full.size===counts.size&&sets[0].size===n&&sets[1].size===n&&new Set([...sets[0],...sets[1]]).size===2*n,"actual replay");
  results.push({R,h,n,baseline,K:full.size,gcd:G,attempts,accepted,rejectedDup,rowOverlap,maxOverlap,erasedEdges:erased,minPin,allPins,trace,modes:cur.map(c=>c.map(m=>m.mode)),coordinates:cur.map(c=>c.map(m=>m.v))});
 }
 return{q,words:W,evaluatedPairs,results};
}
console.log(JSON.stringify(search(),null,2));
