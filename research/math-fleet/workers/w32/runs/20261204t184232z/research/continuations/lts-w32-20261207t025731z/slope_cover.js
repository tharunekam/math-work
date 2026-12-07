function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}

function mod(a,p){return (a%p+p)%p}

function inv(a,p){let x=0n,y=1n,r=p,s=mod(a,p);while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}if(r!==1n)throw Error("nonunit");return mod(x,p)}

function prime(p){if(p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true}

function nextSplit(p){while(p%4!==1||!prime(p))p++;return p}

function rootMinus(p){for(let i=1;i<p;i++)if(i*i%p===p-1)return BigInt(i);throw Error("root")}

function lowerBound(a,x){let l=0,r=a.length;while(l<r){let m=(l+r)>>1;if(a[m]<x)l=m+1;else r=m}return l}

function subsetSums(xs,P){let out=[0n];for(let x of xs)out=out.concat(out.map(y=>mod(y+x,P)));return out}

function smallCRT(basis,P){let h=Math.min(24,basis.length), fixed=basis.slice(h).reduce((a,b)=>a+b,0n),start=mod(fixed-basis.slice(0,h).reduce((a,b)=>a+b,0n),P),a=subsetSums(basis.slice(0,Math.floor(h/2)).map(x=>2n*x),P),b=subsetSums(basis.slice(Math.floor(h/2),h).map(x=>2n*x),P).sort((x,y)=>x<y?-1:x>y?1:0);
let best=P;for(let x of a){let target=mod(-start-x,P),i=lowerBound(b,target);for(let j of [i-1,i,0,b.length-1])if(j>=0&&j<b.length){let u=mod(start+x+b[j],P);u=u<=P-u?u:P-u;if(u>0n&&u<best)best=u;}}if(best===P)throw Error("zero");return {u:best,h,trials:a.length*b.length}}

function run(s,k){let types=new Map(),labels=0;for(let x=0;x<s;x++)for(let y=1;y<2*s;y++){let g=gcd(BigInt(x),BigInt(y)),a=BigInt(x)/g,b=BigInt(y)/g,key=a+","+b;labels++;if(!types.has(key))types.set(key,{a,b,ps:[]})}
let minGood=2*(s-1)*(2*s-1)+1,p=Math.max(29,minGood),P=1n,slots=[],blocks=[];for(let i=0;i<k;i++){let row=[];for(let obj of types.values()){p=nextSplit(p);let q=BigInt(p),r=mod(rootMinus(p)*obj.a*inv(obj.b,q),q);if(mod(obj.a*obj.a+r*r*obj.b*obj.b,q)!==0n)throw Error("root");obj.ps.push(p);row.push(p);P*=q;slots.push([q,r]);p+=4;}blocks.push([row[0],row.at(-1),row.length]);p*=2}
let basis=slots.map(([p,r])=>{let z=P/p;return mod(r*z*inv(z,p),P)}).filter(x=>x!==0n);
let {u,h,trials}=smallCRT(basis,P);if(u<=BigInt(s-1))throw Error("small non-generic");
let n=s*s, A=[],B=[];for(let x=0;x<s;x++)for(let y=0;y<s;y++){A.push([BigInt(x),u*BigInt(y)]);B.push([BigInt(x),u*BigInt(s+y)])}
let hist=new Map(),g=0n,checks=0,labelsVerified=0;for(let [x,y] of A)for(let [z,w] of B){let dx=x-z,dy=(w-y)/u;if(dx<0n)dx=-dx;let v=dx*dx+(w-y)**2n;let d=gcd(dx,dy),key=(dx/d)+","+(dy/d),obj=types.get(key);if(!obj)throw Error("missing type");for(let q of obj.ps){if(v%BigInt(q)!==0n)throw Error("coverage");checks++}hist.set(v,(hist.get(v)||0)+1);g=gcd(g,v)}
if(g!==1n||hist.size!==labels)throw Error("palette/gcd");for(let [key,{a,b,ps}] of types)for(let p of ps){let q=BigInt(p);if((a*a+u*u*b*b)%q!==0n)throw Error("type certificate");labelsVerified++}
let max=u*BigInt(2*s-1);
return {s,n,k,L:labels,T:types.size,blocks,u:String(u),period:String(P),periodDigits:String(P).length,maxCoordinate:String(max),physicalRatioPPB:String(max*1000000000n/P),primitive:true,actualK:hist.size,crossPairs:n*n,checks,labelsVerified,enumeratedSigns:h,mitmCombinations:trials,types:[...types.values()].map(({a,b,ps})=>[String(a),String(b),ps])}}

function main(){let r=[];for(let s of [2,3,4,6,8,10])for(let k of [1,2,3])r.push(run(s,k));return r}

console.log(JSON.stringify(main(),null,2));
