function run(){
 const assert=(b,m)=>{if(!b)throw Error(m)},abs=x=>x<0n?-x:x, norm=([x,y])=>x*x+y*y, gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r}return abs(a)},mod=(a,b)=>(a%b+b)%b;
 function pow(a,e,n){let r=1n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r}
 function prime(n){if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false}assert(n<2n**64n,"prime bound");let d=n-1n,s=0;while(d%2n===0n){d/=2n;s++}for(let a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){a%=n;if(!a)continue;let x=pow(a,d,n);if(x===1n||x===n-1n)continue;let ok=false;for(let j=1;j<s;j++){x=x*x%n;if(x===n-1n){ok=true;break}}if(!ok)return false}return true}
 function moduli(g,m,T){let C=4n*BigInt(m-1)**2n,step=4n*T,start=C+1n,P=[],blocks=[];for(let i=0;i<g;i++){let old=P.reduce((a,b)=>a*b,1n),threshold=C*(i?P.reduce((a,b)=>a+old/b,0n):1n),p=1n+step*((start+step-2n)/step),a=1n,block=[];while(a<=threshold||block.length<2){while(!prime(p))p+=step;block.push(p);a*=p;p+=step}P.push(a);blocks.push(block);start=p*10n}return {P,blocks}}
 function crt(bits,ps){let T=ps.reduce((a,b)=>a*b,1n),r=0n;for(let i=0;i<ps.length;i++){let p=ps[i],v=T/p;r+=BigInt(bits[i])*v*pow(v%p,p-2n,p)}return mod(r,T)}
 function gaussgcd(a,b){function round(x,d){return x<0n?-round(-x,d):(2n*x+d)/(2n*d)}while(norm(b)){let [x,y]=a,[u,v]=b,d=norm(b),c=round(x*u+y*v,d),e=round(y*u-x*v,d);[a,b]=[b,[x-c*u+e*v,y-c*v-e*u]]}return a}
 function gram(d){let r=[];for(let i=0;i<d.length;i++)for(let j=i;j<d.length;j++)r.push(d[i][0]*d[j][0]+d[i][1]*d[j][1]);return r.join(",")}
 function words(rows,g){let w=[[]];for(let i=0;i<g;i++)w=w.flatMap(a=>rows.map(b=>[...a,b]));return w}
 function tagged(groups,g,k,control=false){let ps=groups.flat().map(BigInt),T=ps.reduce((a,b)=>a*b,1n),m=Number(T)*k,A=[],B=[];for(let tag=0;tag<2**groups.length;tag++){let aa=[],bb=[];for(let j=0;j<groups.length;j++){let bit=tag>>j&1;aa.push(bit,bit);bb.push(bit?(control?2:1):0,bit?0:(control?2:1))}for(let [out,bits] of [[A,aa],[B,bb]]){let r=crt(bits,ps),rows=[];for(let x=0;x<k;x++)for(let y=0;y<k;y++)rows.push([r+T*BigInt(x),T*BigInt(y)]);for(let w of words(rows,g))out.push({w,bits,tag})}}return{A,B,T,m,ps}}
 function dense(g,m,n){let rows=[];for(let x=0;x<m;x++)for(let y=0;y<m;y++)rows.push([BigInt(x),BigInt(y)]);let A=[],B=[];for(let w of words(rows,g)){let sum=w.reduce((s,r)=>s+Number(r[0]+r[1]),0);(sum%2?B:A).push({w,tag:0,bits:[]})}let t=Math.min(A.length,B.length,n);function sample(a,t){if(a.length<=t)return a;let keep=[];for(let i=0;i<t;i++)keep.push(a[Math.floor(i*a.length/t)]);return keep}return{A:sample(A,t),B:sample(B,t),m,T:1n,ps:[]}}
 function count(data,setup,requireCover){
 let {A,B,m,T,ps}=data,{P,blocks}=setup,Q=P.reduce((a,b)=>a*b,1n),weights=P.map(p=>Q/p),C=4n*BigInt(m-1)**2n;
 for(let i=0;i<P.length;i++){assert(P[i]>C,"small P");assert(blocks[i].every(p=>prime(p)&&p%4n===1n&&p%T===1n%T),"prime conditions");for(let j=0;j<i;j++)assert(gcd(P[i],P[j])===1n,"coprime");if(i){let R=P.slice(0,i).reduce((a,b)=>a*b,1n);assert(P[i]>C*P.slice(0,i).reduce((a,b)=>a+R/b,0n),"separation")}}
 function coord(w){return w.reduce(([x,y],[u,v],i)=>[x+u*weights[i],y+v*weights[i]],[0n,0n])}
 for(let p of [...A,...B])p.z=coord(p.w);assert(new Set([...A,...B].map(p=>p.z.join(","))).size===A.length+B.length&&A.length===B.length,"disjoint balanced");
 let labels=new Map(),cache=new Map(),G=0n,good=0,covered=0,pin=new Map(),pGood=0,pgByTag={},pinLabelsByTag={},supportSet=new Set(),checks=0;
 for(let ai=0;ai<A.length;ai++)for(let bi=0;bi<B.length;bi++){
 let a=A[ai],b=B[bi],D=norm([a.z[0]-b.z[0],a.z[1]-b.z[1]]);assert(D>0n,"zero");G=gcd(G,D);let d=a.w.map(([x,y],i)=>[x-b.w[i][0],y-b.w[i][1]]),key=d.map(r=>r.join(",")).join(";"),v=cache.get(key);
 if(!v){let z=[0n,0n];for(let r of d)z=gaussgcd(z,r);v={gram:gram(d),content:norm(z)};cache.set(key,v)}
 if(labels.has(D))assert(labels.get(D)===v.gram,"actual Gram collision");else labels.set(D,v.gram);
 let forced=1n,sig="";for(let j=0;j<ps.length;j++){let eq=a.bits[j]===b.bits[j];if(eq)forced*=ps[j];assert((D%ps[j]===0n)===eq,"exact target support");if(eq)assert(D%(ps[j]*ps[j])===0n,"rational square");sig+=eq?"1":"0";checks++}if(ps.length)supportSet.add(sig);if(requireCover)assert(forced>1n,"uncovered");if(forced>1n)covered++;assert(v.content%(forced*forced)===0n,"forced Gaussian content");
 if(v.content===forced*forced)good++;
 if(ai===0){let t=b.tag;pinLabelsByTag[t]??=new Set();pinLabelsByTag[t].add(D);if(v.content===forced*forced){pGood++;pgByTag[t]=(pgByTag[t]||0)+1;pin.set(D,(pin.get(D)||0)+1);assert(pin.get(D)<=8,"good pin orbit cap")}}
 }
 let maxRadius=[...A,...B].reduce((s,p)=>norm(p.z)>s?norm(p.z):s,0n);
 assert(100n*maxRadius<Q*Q,"subperiod");
 return{n:A.length,K:labels.size,edges:A.length*B.length,primitive:G===1n,gcd:String(G),goodEdges:good,coveredEdges:covered,uniqueWords:cache.size,goodAtFirstPin:pGood,goodByTag:pgByTag,pinLabelsByTag:Object.fromEntries(Object.entries(pinLabelsByTag).map(([k,v])=>[k,v.size])),supportClasses:supportSet.size,supportChecks:checks,maxGoodFiber:Math.max(0,...pin.values()),strictSubperiod:true,moduli:P.map(String),primeBlocks:blocks.map(b=>b.map(String))}
 }
 let records=[];
 for(let [g,m,n] of [[3,3,364],[4,2,128],[3,4,192],[4,3,192]]){let data=dense(g,m,n),setup=moduli(g,m,1n);records.push({kind:"dense-or-sparse-grid",g,m,results:count(data,setup,false)})}
 for(let [groups,g,k] of [[[[5,13]],2,3],[[[5,29]],3,2],[[[5,13]],4,2],[[[5,13],[17,29]],3,2]]){let a=tagged(groups,g,k),setup=moduli(g,a.m,a.T);records.push({kind:"bilateral-tag-content",groups,g,k,m:a.m,construction:count(a,setup,true),control:count(tagged(groups,g,k,true),setup,false)})}
 return records
}
console.log(JSON.stringify(run(),null,2));
