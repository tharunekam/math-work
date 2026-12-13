function outer(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a},pow=(g,k)=>{let a=[1n,0n];while(k--)a=mul(a,g);return a};
function isPrime(p){if(p<2||p%2===0)return p===2;for(let d=3;d*d<=p;d+=2)if(p%d===0)return false;return true}
function nextPrimeFactor(a){for(;a<2e5;a+=2)if(isPrime(a*a+1))return [BigInt(a),1n];throw Error("prime window")}
let factors=[[17n,2n],[20n,1n],nextPrimeFactor(1000),nextPrimeFactor(10000),nextPrimeFactor(100000)];
let groups=[[[17n,2n]],factors.slice(0,3),factors],C=[[0n,0n],[1n,0n],[0n,1n]];
function local(g){let h=conj(g),v=[],parity=[];for(let t=0;t<27;t++){let ds=[t%3,Math.floor(t/3)%3,Math.floor(t/9)],a=[0n,0n];for(let j=0;j<3;j++)a=add(a,mul(C[ds[j]],mul(pow(g,j),pow(h,2-j))));v.push(a);parity.push(ds.filter(x=>x).length%2)}return {v,parity}}
function build(m,inner,outer,anchorMode){
let {v,parity}=local(inner),anchor=anchorMode==="unit"?[1n,0n]:pow(conj(inner),2),h=conj(outer),slots=[];
for(let j=0;j<m;j++)slots.push(v.map(c=>mul(c,mul(pow(outer,j),pow(h,m-j)))));
let anchorX=mul(anchor,pow(outer,m)),A=[],B=[],good=[],words=[];
for(let t=0;t<27**m;t++){let x=[0n,0n],n=t,p=0,w=[];for(let j=0;j<m;j++){let u=n%27;n=Math.floor(n/27);w.push(u);x=add(x,slots[j][u]);p^=parity[u]}let y=add(x,anchorX);A.push(p?y:x);B.push(p?x:y);good.push(w.filter(v=>v===5||v===16).length);words.push(w)}
return {A,B,good,words,P:norm(outer),radius2:A.concat(B).map(norm).reduce((a,b)=>a>b?a:b),distinct:new Set(A.concat(B).map(String)).size,v,anchor}}
function count(m,factors,anchorMode){let g=factors.reduce(mul,[1n,0n]),P=norm(g),small=build(m,[2n,1n],g,anchorMode),n=small.A.length; if(small.distinct!==2*n)throw Error("distinct");
let good=small.good,selected=13n*P**BigInt(m),primes=factors.map(norm);
for(let a of small.v)for(let b of small.v)if(String(a)!==String(b))for(let p of primes)if(norm(sub(a,b))%p===0n)throw Error("forbidden");
let labels=new Set(),gg=0n,maxA=0,maxB=0,minGood=Infinity,sumGood=0,checkedEdges=0,primeChecks=0,columns=Array.from({length:n},()=>new Map()),selectedA=0,selectedB=0;
for(let i=0;i<n;i++){let row=new Map();for(let j=0;j<n;j++){let L=norm(sub(small.A[i],small.B[j]));if(L===0n)throw Error("zero");labels.add(L);gg=gcd(gg,L);row.set(L,(row.get(L)||0)+1);columns[j].set(L,(columns[j].get(L)||0)+1);checkedEdges++;
let wa=small.words[i],wb=small.words[j],pa=wa.reduce((s,u)=>s^([u%3,Math.floor(u/3)%3,Math.floor(u/9)].filter(Boolean).length%2),0),pb=wb.reduce((s,u)=>s^([u%3,Math.floor(u/3)%3,Math.floor(u/9)].filter(Boolean).length%2),0);
let support=[];for(let t=0;t<m;t++)if(wa[t]!==wb[t])support.push(t);if(pa!==1-pb)support.push(m);if(!support.length)throw Error("support");let span=support[support.length-1]-support[0];for(let p of primes){let div=p**BigInt(m-span);if(L%div!==0n||L%(div*p)===0n)throw Error("valuation");primeChecks++}}
maxA=Math.max(maxA,...row.values());if(good[i]){let got=row.get(selected)||0;if(got<2*good[i])throw Error("selectedA");minGood=Math.min(minGood,got);sumGood+=2*good[i];selectedA+=got}}
for(let j=0;j<n;j++){maxB=Math.max(maxB,...columns[j].values());if(good[j]){let got=columns[j].get(selected)||0;if(got<2*good[j])throw Error("selectedB");minGood=Math.min(minGood,got);sumGood+=2*good[j];selectedB+=got}}
return {m,n,anchorMode,factors:factors.map(x=>x.map(String)),P:String(P),K:labels.size,gcd:String(gg),subperiod:small.radius2<P**BigInt(2*m),maxA,maxB,goodPinsPerColor:good.filter(Boolean).length,guaranteedSelectedEdgesBoth:sumGood,actualSelectedEdgesA: selectedA,actualSelectedEdgesB:selectedB,minGood,checkedEdges,primeChecks}}
let rows=[];for(let m of [1,2])for(let group of groups)for(let mode of ["unit","local"])rows.push(count(m,group,mode));
return {rows}
}
console.log(JSON.stringify(outer(),null,2));
