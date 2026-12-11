function experiment(){
 const add=(z,w)=>[z[0]+w[0],z[1]+w[1]], sub=(z,w)=>[z[0]-w[0],z[1]-w[1]], conj=z=>[z[0],-z[1]], mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]], norm=z=>z[0]*z[0]+z[1]*z[1], neg=z=>[-z[0],-z[1]], prod=arr=>arr.reduce(mul,[1n,0n]), abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a}, max=arr=>arr.reduce((a,b)=>a>b?a:b), assert=(x,msg)=>{if(!x)throw Error(msg)}, key=z=>z.join(","), divides=(g,z)=>{let q=norm(g),w=mul(z,conj(g));return w[0]%q===0n&&w[1]%q===0n};
 function prime(p){if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
 function gauss(p){assert(p%4===1&&prime(p),"not split prime "+p);for(let a=1;a*a<p;a+=2){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("no factor")}
 const seeds=[13,17,41], ext=[1009,1013,10009,10037], G0=gauss(5);
 function points(l,flip=false,cls=null){
   let rows=seeds.map(gauss).map((z,i)=>{if(flip&&i===0)z=conj(z);return [{z,v:[flip&&i===0?0:1,flip&&i===0?1:0]},{z:mul(conj(z),conj(z)),v:[flip&&i===0?2:0,flip&&i===0?0:2]},{z:mul(z,conj(z)),v:[1,1]}]});
   rows.push(...ext.slice(0,l).map(p=>{let z=gauss(p);return [{z,v:[1,0]},{z:conj(z),v:[0,1]}]}));
   let arr=[{z:[1n,0n],word:[],v:[]}];for(const opts of rows)arr=arr.flatMap(a=>opts.map((b,j)=>({z:mul(a.z,b.z),word:[...a.word,j],v:[...a.v,b.v]})));
   if(cls!==null)arr=arr.filter(a=>a.word.slice(0,3).reduce((x,y)=>x+y,0)%3===cls);
   return arr;
 }
 function caseRun(l,large,control,asym=false){
   let X=points(l,false,asym?0:null),Y=points(l,control,asym?1:null), T2=max(X.map(x=>norm(x.z)))*max(Y.map(y=>norm(y.z))), fixed=[5], G=G0;
   if(large){for(let p=1000001;norm(G)<=4n*T2;p+=4)if(prime(p)){G=mul(G,gauss(p));fixed.push(p)}}
   let Q=norm(G), A=X.map(x=>mul(G,x.z)),B=Y.map(y=>neg(conj(mul(G,y.z)))), R2=max([...A,...B].map(norm)), period=BigInt([...fixed,...seeds,...ext.slice(0,l)].reduce((a,b)=>a*BigInt(b),1n));
   assert(A.length===B.length&&new Set(A.map(key)).size===A.length&&new Set(B.map(key)).size===B.length&&!A.some(a=>new Set(B.map(key)).has(key(a))),"sets not balanced/disjoint");
   assert([...A,...B].every(z=>z[0]%2n!==0n&&z[1]%2n===0n),"parity");
   const n=A.length, cells=new Set(), lab=new Map(), pinsA=Array.from({length:n},()=>new Set()), pinsB=Array.from({length:n},()=>new Set()), selected=new Set(), sig=new Set(), wit=[];let checks=0, g=0n, selectedEdges=0, maxFiber=0, cellCollisions=0;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      let a=A[i],b=B[j],d=norm(sub(a,b));assert(d>0n&&d%4n===0n,"norm parity");g=gcd(g,d/4n);
      let z=mul(X[i].z,Y[j].z),r=norm(X[i].z),s=norm(Y[j].z);assert(d===Q*(r+s)+2n*mul(mul(G,G),z)[0],"bilinear norm");
      let c=[r<s?r:s,r<s?s:r,...z].join(","); cells.add(c);
      let entry=lab.get(d);if(!entry){entry={z,cells:new Set(),first:[i,j,c]};lab.set(d,entry)}else if(!entry.cells.has(c)){assert(divides(conj(G),sub(z,entry.z)),"product congruence");cellCollisions++;if(wit.length<3)wit.push({d:d/4n,previous:entry.first,current:[i,j,c],productDiff:sub(z,entry.z)})}
      entry.cells.add(c);maxFiber=Math.max(maxFiber,entry.cells.size);
      pinsA[i].add(d);pinsB[j].add(d);
      let profile=[];
      for(let k=0;k<fixed.length;k++){assert(d%BigInt(fixed[k])!==0n,"fixed erasure");checks++}
      for(let k=0;k<seeds.length+l;k++){
         let p=BigInt([...seeds,...ext][k]),u=X[i].v[k],v=Y[j].v[k].slice().reverse(),lo=Math.min(u[0],v[0])+Math.min(u[1],v[1]),a0=d,act=0;while(a0%p===0n){a0/=p;act++}
         assert(act>=lo&&(u[0]===v[0]||u[1]===v[1]||act===lo),"variable valuation");checks++;profile.push(act);
      }sig.add(profile.join(","));
      if(X[i].word.slice(3).every((x,k)=>x+Y[j].word[3+k]===1)){selected.add(d);selectedEdges++}
   }
   let strict=Q>4n*T2;assert(!strict||lab.size===cells.size,"strict product collision");assert(R2<period*period,"subperiod");
   return {l,large,control,asym,n,K:lab.size,cells:cells.size,cellLoss:cells.size-lab.size,cellCollisions,maxCellFiber:maxFiber,minPinA:Math.min(...pinsA.map(x=>x.size)),minPinB:Math.min(...pinsB.map(x=>x.size)),gcdAfterSimilarity:g,selectedK:selected.size,selectedEdges,signatures:sig.size,checks,Q,T2,R2,period,fixed,strict,wit};
 }
 let results=[];for(let l=0;l<=4;l++)for(let control of [false,true])results.push(caseRun(l,false,control));
 for(let l=0;l<=2;l++)for(let control of [false,true])results.push(caseRun(l,true,control));
 for(let l=0;l<=3;l++)for(let large of [false,true])results.push(caseRun(l,large,false,true));
 return {seeds,ext,results,totalEdges:results.reduce((a,r)=>a+r.n*r.n,0),totalChecks:results.reduce((a,r)=>a+r.checks,0)}
}
console.log(JSON.stringify(experiment(),(k,v)=>typeof v==='bigint'?v.toString():v,2));
