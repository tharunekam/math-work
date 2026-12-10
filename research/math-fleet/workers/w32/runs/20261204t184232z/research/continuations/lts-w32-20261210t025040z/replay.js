function replay(prior,current){
 const norm=z=>z[0]**2n+z[1]**2n,plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[0],a[1]-b[1]],times=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],same=(a,b)=>a[0]===b[0]&&a[1]===b[1],zero=a=>norm(a)===0n;
 function quotient(a,b){let den=norm(b),x=a[0]*b[0]+a[1]*b[1],y=a[1]*b[0]-a[0]*b[1];return [x,y,den]}
 function round(x,d){return x>=0n?(2n*x+d)/(2n*d):-round(-x,d)}
 function gg(a,b){while(!zero(b)){let [x,y,d]=quotient(a,b);[a,b]=[b,minus(a,times(b,[round(x,d),round(y,d)]))]}return a}
 function exact(a,b){let [x,y,d]=quotient(a,b);if(x%d||y%d)throw Error("not exact");return [x/d,y/d]}
 function inv(a,p){for(let i=1n;i<p;i++)if(a*i%p===1n)return i;throw Error("inv")}
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 let totals={orderedPairs:0,pointResidues:0,labelFiberChecks:0,smallRadiusLabels:0,genericCollisionChecks:0,unrelatedChecks:0,forcedZeroChecks:0,nonemptySideChecks:0,combinatorialChecks:0},cases=[];
 for(const [kind,arr] of [["prior",prior],["new",current]])for(const c of arr){
 const {k,n,ps,scale}=c,A=c.A.map(z=>z.map(BigInt)),P=ps.map(BigInt),q=P.reduce((a,b)=>a*b,1n),X=BigInt(c.cap),mask=i=>[Math.floor(i/k),k+i%k],has=(s,t)=>s.includes(t),union=(a,b)=>[...new Set([...a,...b])],inter=(a,b)=>a.filter(t=>has(b,t)),prod=s=>s.reduce((a,t)=>a*P[t],1n),generic=(i,j)=>Math.floor(i/k)!==Math.floor(j/k)&&i%k!==j%k;
 const roots=P.map(p=>{for(let a=1n;a*a<p;a++){for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return (-a*inv(b,p)%p+p)%p}throw Error("split")});
 const res=(a,t)=>(a[0]+roots[t]*a[1])%P[t]===0n;
 let seen=new Set(),rad=0n,g=0n,labels=new Map(),unord=new Map(),small=4n*X*P.reduce((a,b)=>a>b?a:b,1n)<q;
 for(let i=0;i<n;i++){let a=A[i],key=a.join(",");if(seen.has(key)||a[0]<0n||a[0]===0n&&a[1]<=0n)throw Error("disjoint");seen.add(key);if(norm(a)>rad)rad=norm(a);for(let t=0;t<2*k;t++){if(res(a,t)===has(mask(i),t))throw Error("residue");totals.pointResidues++}
 for(let j=0;j<n;j++){
 let s=minus(a,[-A[j][0],-A[j][1]]),L=norm(s);g=gcd(g,L);totals.orderedPairs++;
 if(L<=0n||L>4n*X)throw Error("radius");
 if(!labels.has(L))labels.set(L,[]);labels.get(L).push([i,j]);
 if(i<=j&&generic(i,j)){if(!unord.has(L))unord.set(L,[]);unord.get(L).push([i,j,s,union(mask(i),mask(j))])}
 }}
 if(rad!==X||g!==1n||labels.size!==(kind==="prior"?c.K:c.after.K))throw Error("palette");
 let maxFiber=0,minMissing=2*k,unrelated=0,genUnrelated=0,budgets=0,forcedZeros=0,examples=[];
 for(const [L,es] of labels){
 const U=P.flatMap((p,t)=>L%p===0n?[]:[t]),u0=U.filter(t=>t<k).length,u1=U.length-u0;
 if(u0>2||u1>2||L%(q/prod(U)))throw Error("coverage");
 let bound=[k*k,2*k-1,2][u0]*[k*k,2*k-1,2][u1];
 if(es.length>bound)throw Error("type capacity");if(small){if(U.length<2||es.length>(2*k-1)**2)throw Error("small radius cap");totals.smallRadiusLabels++}
 for(const [i,j] of es)if(U.some(t=>!has(union(mask(i),mask(j)),t)))throw Error("support");
 maxFiber=Math.max(maxFiber,es.length);minMissing=Math.min(minMissing,U.length);totals.labelFiberChecks++;
 if(new Set(es.map(([i,j])=>union(mask(i),mask(j)).sort((a,b)=>a-b).join(","))).size>1)unrelated++;
 const rs=unord.get(L)||[];let different=false;
 for(let i=0;i<rs.length;i++)for(let j=i+1;j<rs.length;j++){
 const [ai,bi,s,S]=rs[i],[ci,di,t,T]=rs[j],J=inter(S,T),W=union(S,T),F=W.filter(t=>!has(J,t));
 const G=gg(s,t),e=exact(s,G),f=exact(t,G),D=norm(e),M=q/prod(W);
 if(D!==norm(f)||D<=0n||L%(M*D)||D%prod(F)||L%(q/prod(J)))throw Error("denominator");
 if(J.length===0&&4n*X<q)throw Error("disjoint support");
 let aa=times(f,A[ai]),bb=times(f,A[bi]),cc=times(e,A[ci]),dd=times(e,A[di]);
 if(!same(plus(aa,bb),plus(cc,dd)))throw Error("transport");
 let H=J.filter(t=>has(mask(ai),t)!==has(mask(ci),t)),I=J.filter(t=>!has(H,t)),v=minus(aa,cc),w=minus(aa,dd),nv=norm(v),nw=norm(w);
 if(nv+nw>4n*X*D)throw Error("parallelogram");
 let C=0n;
 for(const [K,V] of [[H,v],[I,w]]){
 for(let h=0;h<2*k;h++)if(!has(K,h)&&!res(V,h))throw Error("side divisibility");
 if(K.length){if(zero(V)||norm(V)<q/prod(K)||norm(V)%(q/prod(K)))throw Error("nonzero side");C+=q/prod(K);totals.nonemptySideChecks++}
 else if(4n*X*D<q){if(!zero(V))throw Error("forced zero");forcedZeros++;totals.forcedZeroChecks++}
 }
 if(C>4n*X*D||C*M>4n*X*L)throw Error("combined budget");
 totals.genericCollisionChecks++;budgets++;
 if(F.length){different=true;totals.unrelatedChecks++;if(examples.length<6)examples.push({edges:[[ai,bi],[ci,di]],U,J,H,I,F,L:String(L),D:String(D),M:String(M),C:String(C),s:s.map(String),t:t.map(String)})}
 }
 if(different)genUnrelated++;
 }
 cases.push({kind,k,n,scale,K:labels.size,small,minMissing,maxFiber,unrelated,genUnrelated,budgets,forcedZeros,examples});
 }
 // Independently enumerate ordered row/column words and all prescribed two-slot subsets.
 for(let k=2;k<=8;k++){
 let words=Array.from({length:k*k},(_,i)=>[Math.floor(i/k),k+i%k]);
 for(let a=0;a<2*k;a++)for(let b=a+1;b<2*k;b++){
 let count=0;for(let x of words)for(let y of words){let S=[...x,...y];if(S.includes(a)&&S.includes(b))count++}
 let expected=(a<k)===(b<k)?2*k*k:(2*k-1)**2;
 if(count!==expected||count>(2*k-1)**2)throw Error("combinatorial count");totals.combinatorialChecks++;
 }}
 return {totals,cases};
}
const prior=require('../lts-w32-20261210t015359z/norm-rectangle.json'),current=require('./cross-fingerprint.json');
console.log(JSON.stringify(replay(prior,current),null,2));
