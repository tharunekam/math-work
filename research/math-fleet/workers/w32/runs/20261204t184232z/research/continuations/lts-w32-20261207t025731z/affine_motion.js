function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}

function mod(a,p){return (a%p+p)%p}

function inv(a,p){let r=p,s=mod(a,p),x=0n,y=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[x,y]=[y,x-q*y]}if(r!==1n)throw Error("nonunit");return mod(x,p)}

function prime(p){if(p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true}

function nextSplit(p){while(p%4!==1||!prime(p))p++;return p}

function sqrtMinus(p){for(let i=1;i<p;i++)if(i*i%p===p-1)return BigInt(i);throw Error("no root")}

function norm(x,y){return x*x+y*y}

function masks(n,mode){const A=[],B=[];for(let j=0;A.length<n;j++){for(let i=0;i<=j&&A.length<n;i++){let x=mode===0?i:j-i,y=mode===0?-(j-i):-i;A.push([x,y]);}}for(let j=0;B.length<n;j++){for(let i=j;i>=0&&B.length<n;i--)B.push([i,j-i+1]);}return [A,B]}

function evaluate(n,mode,k){let [A,B]=masks(n,mode);const labels=new Map(), edges=[];for(let [x,y] of A)for(let [u,v] of B){let X=BigInt(x-u),Y=BigInt(y-v),U=BigInt(-u-v),V=BigInt(x-v+1),c=[norm(X,Y),2n*(X*U+Y*V),norm(U,V)],key=c.join(",");if(!labels.has(key))labels.set(key,{c,X,Y,U,V,roots:[],primes:[]});edges.push(key)}let p=29,blocks=[],P=10n,slots=[];for(let j=0;j<k;j++){let row=[];for(let obj of labels.values()){p=nextSplit(p);let q=BigInt(p),i=sqrtMinus(p);let rr=[];for(let s of [1n,-1n]){let a=mod(obj.U+s*i*obj.V,q),b=mod(obj.X+s*i*obj.Y,q);if(a!==0n)rr.push(mod(-b*inv(a,q),q));else if(b===0n)rr.push(0n);}rr=[...new Set(rr.map(String))].map(BigInt);if(!rr.length)throw Error("no root");for(let r of rr){let [a,b,c]=obj.c;if(mod(a+b*r+c*r*r,q)!==0n)throw Error("bad root")}slots.push({q,rr});row.push(p);obj.primes.push(p);P*=q;p+=4;}blocks.push([row[0],row.at(-1),row.length]);p*=2;}
let basis=slots.map(({q,rr})=>{let z=P/q;return rr.map(r=>r*z*inv(z,q)%P)});
let seed=BigInt(100*n+10*mode+k), best=P;for(let trial=0;trial<128;trial++){let t=0n;for(let b of basis){seed=(seed*1664525n+1013904223n)%4294967296n;t+=b[Number((seed>>16n)%BigInt(b.length))]}t=mod(t,P);if(t>0n&&t<best)best=t}let t=best;if(t===P)throw Error("no positive CRT witness");let a=A.map(([x,y])=>[BigInt(x),BigInt(y)+t*BigInt(x)]),b=B.map(([u,v])=>[BigInt(u)+t*BigInt(u+v),BigInt(v)+t*BigInt(v-1)]);if(new Set([...a,...b].map(z=>z.join(","))).size!==2*n)throw Error("overlap");let palette=new Map(), g=0n,checks=0,max=0n, polynomialMatches=0;for(let i=0;i<n;i++){for(let j=0;j<n;j++){let z=norm(a[i][0]-b[j][0],a[i][1]-b[j][1]);let obj=labels.get(edges[i*n+j]);let [c0,c1,c2]=obj.c;if(z!==c0+c1*t+c2*t*t)throw Error("polynomial mismatch");polynomialMatches++;for(let p of obj.primes){if(z%BigInt(p)!==0n)throw Error("uncovered");checks++}g=gcd(g,z);palette.set(z,(palette.get(z)||0)+1)}}if(g!==1n)throw Error("nonprimitive");for(let z of [...a,...b].flat()){if(z<0n)z=-z;if(z>max)max=z}return {n,mode,k,blocks,labels:labels.size,palette:palette.size,checks,polynomialMatches,primitive:g===1n,periodDigits:String(P).length,t:String(t),P:String(P),max:String(max),physicalRatioPPM:Number(max*1000000n/P),maxMultiplicity:Math.max(...palette.values()),A,B};}

function main(){let res=[];for(let n of [4,6,8,12,16])for(let mode of [0,1])for(let k of [1,2,3])res.push(evaluate(n,mode,k));return res}

console.log(JSON.stringify(main(),null,2));
