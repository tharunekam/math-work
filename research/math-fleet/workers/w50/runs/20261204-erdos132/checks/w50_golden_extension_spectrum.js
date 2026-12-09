// Exact golden-field real extension census through ten distances; Node.js, no dependencies.
function goldenSpectrum(){
 const z=[0n,0n],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+3n*a[1]*b[1]],sc=(a,k)=>[a[0]*k,a[1]*k],sq=a=>mul(a,a),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],key=a=>a.join(",");
 const assert=(c,m)=>{if(!c)throw Error(m)};
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
 function ratio(a,b){let conj=[b[0]+3n*b[1],-b[1]],num=mul(a,conj),den=mul(b,conj);assert(den[1]===0n&&den[0]!==0n,"den");let g=gcd(gcd(num[0],num[1]),den[0]);if(den[0]<0n)g=-g;return [num[0]/g,num[1]/g,den[0]/g]}
 function fadd(a,b){let r=0,p=1;for(let k=0;k<4;k++,p*=3)r+=((Math.floor(a/p)+Math.floor(b/p))%3)*p;return r}
 function shift(a){let h=Math.floor(a/27);return fadd((a%27)*3,h+3*((3-h)%3))}
 function fmul(a,b){let r=0;while(b){for(let i=0;i<b%3;i++)r=fadd(r,a);b=Math.floor(b/3);a=shift(a)}return r}
 function norm(a){let b=1;for(let i=0;i<10;i++)b=fmul(b,a);return b}
 const labs=[1,2,43,44,75,76,77],cases=[
 ["A",[0,1,3,5,10,23,27,29,34,43,57],[[1,0],[-1,3],[1,2],[-1,5],[0,1],[1,1],[-1,4]]],
 ["B",[0,1,3,11,14,35,39,43,56,65,71],[[1,0],[8,-3],[4,-1],[11,-4],[15,-5],[1,1],[29,-11]]]];
 let out=[];
 for(let [name,pts,values] of cases){
 const P=values.map(a=>a.map(BigInt)),n=pts.length;
 const d=pts.map((a,i)=>pts.map((b,j)=>i===j?z:P[labs.indexOf(norm(fadd(a,fadd(b,b))))]));
 const g=(i,j)=>sub(add(d[0][i],d[0][j]),d[i][j]),D=sub(mul(g(1,1),g(2,2)),sq(g(1,2)));
 const X=pts.map((_,i)=>g(1,i)),Y=pts.map((_,i)=>sub(sc(g(2,i),2n),mul(g(1,2),X[i])));
 const Q=(x,y)=>add(mul(D,sq(x)),sq(y)),fourD=sc(D,4n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)assert(eq(Q(sub(X[i],X[j]),sub(Y[i],Y[j])),mul(fourD,d[i][j])),"chart");
 const F=X.map((x,i)=>Q(x,Y[i]));let maxLine=0,triples=0,assignments=0,anchorPassed=0;const seen=new Map();
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 let dx=sub(X[j],X[i]),dy=sub(Y[j],Y[i]);maxLine=Math.max(maxLine,pts.filter((_,h)=>eq(mul(dx,sub(Y[h],Y[i])),mul(dy,sub(X[h],X[i])))).length);
 for(let k=j+1;k<n;k++){
 let a=sc(mul(D,dx),2n),b=sc(dy,2n),c=sc(mul(D,sub(X[k],X[i])),2n),e=sc(sub(Y[k],Y[i]),2n),E=sub(mul(a,e),mul(b,c));if(eq(E,z))continue;triples++;
 let den=mul(fourD,sq(E)),old=new Set(P.map(p=>key(mul(den,p))));
 const solve=(r,s,t)=>{let R=sub(sub(F[j],F[i]),mul(fourD,sub(s,r))),S=sub(sub(F[k],F[i]),mul(fourD,sub(t,r)));return [sub(mul(R,e),mul(b,S)),sub(mul(a,S),mul(c,R))]};
 const dist=(u,v,h)=>Q(sub(u,mul(E,X[h])),sub(v,mul(E,Y[h])));
 const record=(u,v)=>{let ds=pts.map((_,h)=>dist(u,v,h));if(ds.some(x=>eq(x,z)))return;let fresh=new Map();for(let x of ds)if(!old.has(key(x)))fresh.set(key(x),x);if(fresh.size>3)return;
 let xx=ratio(u,E),yy=ratio(v,E),fk=[...fresh.values()].map(x=>key(ratio(x,den))).sort();assert(xx[2]===1n&&yy[2]===1n,"all retained coordinates integral");
 let xy=[xx.slice(0,2),yy.slice(0,2)],id=xy.map(key).join(";");if(!seen.has(id))seen.set(id,{xy,fresh:fk});else assert(seen.get(id).fresh.join(";")===fk.join(";"),"consistent record")};
 record(...solve(z,z,z));
 for(let r of P)for(let s of P)for(let t of P){assignments++;let [u,v]=solve(r,s,t);if(!eq(dist(u,v,i),mul(den,r)))continue;assert(eq(dist(u,v,j),mul(den,s))&&eq(dist(u,v,k),mul(den,t)),"distance");anchorPassed++;record(u,v)}
 }}
 assert(n-6>maxLine,"coverage for <=3 new labels");
 const old=new Set(P.map(p=>key([...p,1n]))),cand=[...seen.values()].sort((a,b)=>a.xy.map(key).join(";").localeCompare(b.xy.map(key).join(";")));
 const pair=(p,q)=>key(ratio(Q(sub(p[0],q[0]),sub(p[1],q[1])),fourD));
 let hist={};for(let r of cand)hist[r.fresh.length]=(hist[r.fresh.length]||0)+1;
 const base=X.map((x,i)=>[x,Y[i]]),links=cand.map((a,i)=>cand.map((b,j)=>i===j?null:pair(a.xy,b.xy)));
 let byBudget={};
 for(let budget of [1,2,3]){
 let sizes={},minRare=Infinity,max=0,maxCount=0,maxHist={},examples=[];
 function go(chosen,start,labels){
   sizes[chosen.length]=(sizes[chosen.length]||0)+1;
   let all=base.concat(chosen.map(i=>cand[i].xy)),counts=new Map();
   for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++){let l=pair(all[i],all[j]);counts.set(l,(counts.get(l)||0)+1)}
   assert(counts.size===7+labels.size,"palette accounting");
   let multiplicities=[...counts.values()].sort((a,b)=>a-b),rare=multiplicities.filter(c=>c<=all.length).length;
   minRare=Math.min(minRare,rare);
   if(chosen.length>max){max=chosen.length;maxCount=0;maxHist={};examples=[]}
   if(chosen.length===max){maxCount++;let k=multiplicities.join(",");maxHist[k]=(maxHist[k]||0)+1;examples.push(chosen.slice())}
   for(let j=start;j<cand.length;j++){
     let next=new Set([...labels,...cand[j].fresh,...chosen.map(i=>links[i][j])].filter(l=>!old.has(l)));
     if(next.size<=budget)go([...chosen,j],j+1,next);
   }
 }
 go([],0,new Set());byBudget[budget]={sizes,maxAdded:max,maxCount,maxHist,minRare,maximalExamples:examples};
 }
 out.push({case:name,maxLine,triples,assignments,anchorPassed,histogram:hist,byBudget,candidates:cand.map(r=>({xy:r.xy.map(key),fresh:r.fresh}))});
 }
 return out;
}
console.log(JSON.stringify(goldenSpectrum(),null,2));
