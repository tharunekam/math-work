function experiment(){
const blocks=[[[5,2,1],[13,3,2],[17,4,1]],[[29,5,2],[37,6,1],[41,5,4]],[[73,8,3],[89,8,5],[97,9,4]]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, sq=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]);
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const pow=(z,e)=>{let t=[1n,0n];while(e--)t=mul(t,z);return t};
const v=(x,p)=>{if(x===0n)throw Error("zero");let t=0;while(x%p===0n){x/=p;t++}return t};
let rows=[],counts={pairs:0,slotTests:0,independentPairs:0,ambiguousSlots:0,tagFiberChecks:0};
for(let k=1;k<=3;k++)for(const e of [2,3,4])for(const layers of [1,2,4]){
let slots=blocks.slice(0,k).flat(), primes=slots.map(s=>BigInt(s[0])), tags=[];
for(let t=0;t<4**k;t++){let bits=[];for(let i=0;i<k;i++){let d=(t>>(2*i))&3;bits.push(d&1,d>>1,(d&1)^(d>>1))}tags.push(bits)}
let A=[],B=[];
for(let side=0;side<2;side++)for(let t=0;t<tags.length;t++)for(let l=0;l<layers;l++){
let tag=tags[t],z=[1n,0n],r=side?3n:7n,vals=Array(3*k).fill(0);
for(let i=0;i<k;i++){let q=3*i+((t+2*l+side+i)%3);vals[q]=1+((t+l+i+side)%(e-1));r*=primes[q]**BigInt(vals[q])}
r*=2n**BigInt(l);
for(let j=0;j<slots.length;j++){let [,x,y]=slots[j];z=mul(z,pow([BigInt(x),BigInt(tag[j]?-y:y)],e))}
let point=z.map(x=>x*r);(side?B:A).push({point,tag,vals,r});
}
let coord=new Set([...A,...B].map(a=>a.point.join(",")));if(coord.size!==A.length+B.length)throw Error("overlap");
let h=new Map(),h2=new Map(),g=0n,maxFiber=0,maxAmb=0, allPin=new Map(), n=A.length;
for(let i=0;i<n;i++){let a=A[i], pinned=new Map();for(let j=0;j<n;j++){let b=B[j],N=sq(a.point,b.point);if(N<=0n)throw Error("norm");
counts.pairs++;h.set(N,(h.get(N)||0)+1);g=gcd(g,N);
let amb=Array(k).fill(0),recover=[];
for(let s=0;s<slots.length;s++){let p=primes[s],alpha=a.vals[s],beta=b.vals[s],w=v(N,p),diff=a.tag[s]!==b.tag[s];
if(v(a.r,p)!==alpha||v(b.r,p)!==beta)throw Error("radial vals");
if(diff ? w!==alpha+beta : (w<e+2*Math.min(alpha,beta)||(alpha!==beta&&w!==e+2*Math.min(alpha,beta))))throw Error("valuation");
let possibleDiff=w>=alpha&&w<alpha+e,possibleSame=(w>=e+2*alpha)|| (w>=e&&w<e+2*alpha&&(w-e)%2===0);
if(diff?!possibleDiff:!possibleSame)throw Error("signature");
if(possibleDiff&&possibleSame){amb[Math.floor(s/3)]++;recover.push(null);counts.ambiguousSlots++}else recover.push(possibleDiff?1:0);
counts.slotTests++;
}
for(let k0=0;k0<k;k0++){let sl=recover.slice(k0*3,k0*3+3),idx=sl.indexOf(null);if(amb[k0]>1)throw Error("too ambiguous");if(idx>=0)sl[idx]=sl.reduce((x,y)=>x^(y??0),0);for(let q=0;q<3;q++)if(sl[q]!== (a.tag[k0*3+q]^b.tag[k0*3+q]))throw Error("recovery")}
for(let k0=0;k0<k;k0++)if(!primes.slice(3*k0,3*k0+3).some(p=>N%(p**BigInt(e))===0n))throw Error("coverage");
maxAmb=Math.max(maxAmb,...amb);
let entry=pinned.get(N)||{tag:b.tag.join(""),count:0};if(entry.tag!==b.tag.join(""))throw Error("tag fiber");entry.count++;pinned.set(N,entry);
}for(let entry of pinned.values()){maxFiber=Math.max(maxFiber,entry.count);if(entry.count>2)throw Error("fiber");counts.tagFiberChecks++}}
for(let a of A)for(let b of B){let N=norm(a.point)+norm(b.point)-2n*(a.point[0]*b.point[0]+a.point[1]*b.point[1]);h2.set(N,(h2.get(N)||0)+1);counts.independentPairs++}if(h.size!==h2.size||[...h].some(([x,c])=>h2.get(x)!==c))throw Error("hist");
rows.push({k,e,layers,n,K:h.size,gcd:g.toString(),maxFiber,maxAmb,pointsA:A.map(a=>a.point.map(String)),pointsB:B.map(b=>b.point.map(String))});
}
return {counts,rows};
}
console.log(JSON.stringify(experiment(),null,2));
