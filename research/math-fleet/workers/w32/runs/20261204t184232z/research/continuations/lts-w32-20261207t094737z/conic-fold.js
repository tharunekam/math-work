function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}

function mod(a,p){let v=a%p;return v<0n?v+p:v}

function pow(a,e,p){let v=1n;a=mod(a,p);while(e){if(e&1n)v=v*a%p;a=a*a%p;e>>=1n}return v}

function sqrtmod(a,p){a=mod(a,p);if(a===0n)return 0n;if(pow(a,(p-1n)/2n,p)!==1n)return null;let q=p-1n,s=0;while(q%2n===0n){q/=2n;s++}let z=2n;while(pow(z,(p-1n)/2n,p)!==p-1n)z++;let c=pow(z,q,p),x=pow(a,(q+1n)/2n,p),t=pow(a,q,p),m=s;while(t!==1n){let j=1,tj=t*t%p;while(tj!==1n){tj=tj*tj%p;j++}if(j>=m)throw Error("sqrtmod");let b=pow(c,1n<<BigInt(m-j-1),p);x=x*b%p;t=t*b%p*b%p;c=b*b%p;m=j}if(x*x%p!==a)throw Error("sqrt verification");return x}

function primes(lo,hi){const s=new Uint8Array(hi);for(let j=2;j*j<hi;j++)if(!s[j])for(let k=j*j;k<hi;k+=j)s[k]=1;let out=[];for(let p=Math.max(lo,5);p<hi;p++)if(!s[p]&&p%4===1)out.push(BigInt(p));return out}

function crt(x,M,r,p){return [x+M*mod((r-x)*pow(M,p-2n,p),p),M*p]}

function lift(x,M,min){return x>=min?x:x+M*((min-x+M-1n)/M)}

function labels(m,r){let raw=[],free=[];for(let k=0;k<m;k+=2)for(let h=1;h<r;h+=2)raw.push([k,h,0,"E"]);for(let k=1;k<m-1;k+=2)for(let h=2-r;h<r;h+=2)raw.push([k,h,1,"O"]);for(let k=1;k<m;k+=2)for(let h=2-r;h<r;h+=2)free.push([k,h,0,"F0"]);for(let k=2;k<m;k+=4)for(let h=1-r;h<r;h+=2)free.push([k,h,-1,"F1"]);const poly=([k,h,d])=>[(h+d)**2,4*k*k+6*(h+d)*(d-h),9*(d-h)**2];let core=new Map;for(let v of raw){let key=poly(v).join(",");if(!core.has(key))core.set(key,v)}return {raw,core:[...core.values()],free,polys:[...core.keys()].map(k=>k.split(",").map(Number))}}

function make(m,r,starts,extra){const {raw,core,free,polys}=labels(m,r);let z=0n,P0=1n,blocks=[],maxP=0;for(let start of starts){let ps=primes(start,2*start),used=new Set,cr=[],fr=[];for(let L of core){let [k,h,d]=L.map((x,i)=>i<3?BigInt(x):x);let D=3n*h*h-3n*d*d-k*k,chosen=null;for(let p of ps){if(used.has(p)||mod(h+d,p)===0n)continue;let sq=sqrtmod(D,p);if(sq===null)continue;let ip=sqrtmod(-1n,p);let residue=mod((-ip*k+sq)*pow(h+d,p-2n,p),p);let v=(h+d)*residue*residue+3n*(d-h);if(mod(v*v+4n*k*k*residue*residue,p)!==0n)throw Error("core root");chosen={p,residue,L};break}if(!chosen)throw Error("core prime shortage");used.add(chosen.p);[z,P0]=crt(z,P0,chosen.residue,chosen.p);cr.push(chosen)}let left=ps.filter(p=>!used.has(p));if(left.length<free.length+extra)throw Error("free prime shortage");for(let t=0;t<free.length+extra;t++)fr.push({p:left[t],L:free[t%free.length]});blocks.push({start,core:cr,free:fr});}
[z,P0]=crt(z,P0,0n,2n);[z,P0]=crt(z,P0,1n,3n); // P0 temporarily includes auxiliary factors.
let cap=1;for(let p of polys)for(let q of polys)cap=Math.max(cap,1+Math.abs(p[1]-q[1]),1+Math.abs(p[2]-q[2]));z=lift(z,P0,BigInt(Math.max(4,cap+12*r)));P0/=6n;let a=2n*z,c=z*z-3n,b=z*z+3n;if(gcd(a,c)!==1n||b*b!==3n*a*a+c*c)throw Error("conic");
let f=0n,P1=1n;for(let block of blocks)for(let e of block.free){let [k,h,d]=e.L.slice(0,3).map(BigInt),p=e.p,ip=sqrtmod(-1n,p);let res=mod(-c*h-b*d+ip*a*k,p);[f,P1]=crt(f,P1,res,p);e.residue=res}
let C=0n,S=0n;const abs=x=>x<0n?-x:x;const norm=([k,h,d])=>a*a*BigInt(k*k)+(c*BigInt(h)+b*BigInt(d))**2n;for(let L of core){let v=norm(L);if(v>C)C=v}for(let [k,h,d] of free){let s=abs(c*BigInt(h)+b*BigInt(d));if(s>S)S=s}
let CsqrtBound=a*BigInt(m-1)+c*BigInt(r-1)+b;f=lift(f,P1,S+CsqrtBound+a*a*BigInt((m-1)**2)+1n);
const pts=[[],[]];for(let j=0;j<m;j++)for(let l=0;l<r;l++)pts[(j+l)%2].push([a*BigInt(j),c*BigInt(l)+[0n,b,0n,f][j%4]]);
const palette=new Map;let pairs=0,coverage=0,g=0n,forcedPins=0;for(let [x,y] of pts[0])for(let [u,v] of pts[1]){let d=(x-u)**2n+(y-v)**2n;pairs++;if(d===0n)throw Error("overlap");palette.set(d,(palette.get(d)||0)+1);g=gcd(g,d)}
const expected=m*r/2+(m-1)*(r-1)-1;if(palette.size!==expected||g!==1n)throw Error("actual palette "+palette.size+" expected "+expected);
for(let d of palette.keys())for(let block of blocks){if(![...block.core,...block.free].some(e=>d%e.p===0n))throw Error("coverage");coverage++}
let H=0n;for(let color of pts)for(let pt of color)for(let x of pt)if(abs(x)>H)H=abs(x);
if(H>=P0*P1)throw Error("no sparse relative height");
const coreVals=new Set(core.map(norm));if(coreVals.size!==core.length)throw Error("accidental core collision");
const freeVals=new Set(free.map(([k,h,d])=>a*a*BigInt(k*k)+(f+c*BigInt(h)+b*BigInt(d))**2n));if(freeVals.size!==free.length||[...freeVals].some(d=>coreVals.has(d)))throw Error("accidental free collision");
for(let j=0;j<m;j+=2)for(let l=0;l<r;l++){let j1=j%4===0?j+1:j-1,j2=j+2<m?j+2:j-2,l2=l+1<r?l+1:l-1;let pin=[a*BigInt(j),c*BigInt(l)],p1=[a*BigInt(j1),c*BigInt(l)+b],p2=[a*BigInt(j2),c*BigInt(l2)];let d1=(pin[0]-p1[0])**2n+(pin[1]-p1[1])**2n,d2=(pin[0]-p2[0])**2n+(pin[1]-p2[1])**2n;if(d1!==d2||d1!==a*a+b*b||(j+l)%2===(j1+l)%2||(j+l)%2===(j2+l2)%2)throw Error("pin");forcedPins++}
return {m,r,n:m*r/2,starts,extra,z,a,b,c,f,P0,P1,H,ratioExponent:(P0*P1).toString().length-H.toString().length,pairs,coverage,forcedPins,coreCount:core.length,freeCount:free.length,K:palette.size,blocks}
}

function main(){const results=[];for(let [m,r] of [[4,2],[4,4],[8,2],[8,4],[8,6],[12,4],[12,6],[16,8]])for(let starts of [[5000,50000],[5000,50000,500000]])results.push(make(m,r,starts,4));return results}
console.log(JSON.stringify(main(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
