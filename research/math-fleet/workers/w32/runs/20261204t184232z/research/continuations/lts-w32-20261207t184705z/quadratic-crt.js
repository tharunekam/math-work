function crt(){
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],scale=([a,b],c)=>[a*c,b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,abs=x=>x<0n?-x:x;
const mod=(a,p)=>(a%p+p)%p, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},inv=(a,p)=>{let b=p,x=1n,y=0n;a=mod(a,p);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,p)};
const round=(a,b)=>a<0n?-round(-a,b):(2n*a+b)/(2n*b),reduce=(a,g)=>{let q=mul(a,conj(g)),N=norm(g);return sub(a,mul(g,q.map(x=>round(x,N))))};
const prime=p=>{if(p<2||p%2===0)return p===2;for(let k=3;k*k<=p;k+=2)if(p%k===0)return false;return true};
const factor=p=>{for(let x=1;x*x<p;x++){let y=Math.sqrt(p-x*x);if(Number.isInteger(y))return [BigInt(x),BigInt(y)]}throw Error("factor")};
const val=(a,s,p)=>mod(a[0]+s*a[1],p);
const coeff=(a,b,D,d,t)=>{let [X,Y]=mul(a,d),[x,y]=mul(b,d);Y+=t;return [X*X+Y*Y+D*(x*x+y*y),2n*(X*x+Y*y)]};
const make=(w,h)=>{let A=[],B=[];for(let x=0;x<w;x++)for(let y=0;y<h;y++)((x+y)%2?B:A).push([BigInt(x),BigInt(y)]);return [A,B]};
let results=[];for(const [w,h,r,D,starts,extra] of [[2,2,2,2,[29,1009,100003],0],[4,2,2,3,[101,10007,1000003],2],[4,2,3,5,[101,10007,1000003,10000019],3],[4,4,3,2,[1009,100003,10000019],1]]){
let [U,V]=make(w,h),ds=new Map();for(let u of U)for(let v of V){let d=sub(u,v);ds.set(d.join(","),d)}let labels=[];for(let d of ds.values())for(let t=1-r;t<r;t++)labels.push([d,BigInt(t)]);let a=[0n,0n],g=[1n,0n],alloc=[],P=1n;
for(let start of starts){let block=[],p=start;for(let j=0;j<labels.length+extra;j++){while(p%4!==1||!prime(p)||labels.some(([d])=>norm(d)%BigInt(p)===0n))p++;let q=BigInt(p),f=factor(p),s=mod(-f[0]*inv(f[1],q),q),[d,t]=labels[j%labels.length],target=mod(-s*t*inv(val(d,s,q),q),q),k=mod((target-val(a,s,q))*inv(val(g,s,q),q),q);a=add(a,scale(g,k));g=mul(g,f);a=reduce(a,g);P*=q;block.push({p:q.toString(),root:s.toString(),d:d.map(String),t:t.toString()});p+=4;}alloc.push(block)}
let b=g,choices=[];for(let sx=-1;sx<=1;sx++)for(let sy=-1;sy<=1;sy++){let z=add(a,mul(g,[BigInt(sx),BigInt(sy)])),S=new Map();for(let u of U)for(let v of V)for(let j=0;j<r;j++)for(let k=0;k<r;k++){let label=coeff(z,b,BigInt(D),sub(u,v),BigInt(j-k)),key=label.join(",");S.set(key,(S.get(key)||0)+1)}choices.push({z,S,sx,sy})}choices.sort((a,b)=>a.S.size-b.S.size);let {z,S,sx,sy}=choices[0],checks=0,common=0n,primitive2=false,pinnedMax=0;for(let [key,c] of S){let [R,I]=key.split(",").map(BigInt);common=gcd(gcd(common,R),I);if(R%2n!==0n&&I%2n===0n)primitive2=true;for(let block of alloc){if(!block.some(({p})=>R%BigInt(p)===0n&&I%BigInt(p)===0n))throw Error("cover");checks+=c}}
for(let u of U)for(let j=0;j<r;j++){let seen=new Map();for(let v of V)for(let k=0;k<r;k++){let key=coeff(z,b,BigInt(D),sub(u,v),BigInt(j-k)).join(",");seen.set(key,(seen.get(key)||0)+1)}pinnedMax=Math.max(pinnedMax,...seen.values())}
if(common!==1n||!primitive2||norm(b)!==P)throw Error("primitive or norm");
let H=BigInt(w+h)*(abs(z[0])+abs(z[1])+BigInt(D)*(abs(b[0])+abs(b[1])))+BigInt(r), exponent=0,power=1n;while(H*power*10n<P){power*=10n;exponent++}
let generic=new Set(labels.map(([d,t])=>[norm(d),t*d[0],t*d[1],t*t].join(","))).size;
results.push({w,h,r,D,n:U.length*r,a:z.map(String),b:b.map(String),period:P.toString(),heightBound:H.toString(),exponent,alloc,choices:choices.map(c=>({sx:c.sx,sy:c.sy,K:c.S.size})),chosen:[sx,sy],K:S.size,generic,checks,pairs:(U.length*r)**2,pinnedMax,primitive:common.toString(),histogram:[...S.values()].reduce((h,x)=>(h[x]=(h[x]||0)+1,h),{})})
}return results;
}
console.log(JSON.stringify(crt(),null,2));
