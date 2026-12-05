function change(n,lm,pow,d,points,gens) {const q=1n<<BigInt(n),mask=q-1n;const dim=x=>x.toString(2).length-1;
for(let generator of gens) {let table=new Map(),p=1n;
function reduce(v,c){while(v){let row=table.get(dim(v));if(!row)break;v^=row[0];c^=row[1]}return [v,c]}
for(let i=0;i<n;i++){let [v,c]=reduce(p,1n<<BigInt(i));if(!v)break;table.set(dim(v),[v,c]);p=lm(p,generator)}
if(table.size!==n)continue;
let mod=reduce(p,q)[1];function proj(x){let [v,c]=reduce(x,0n);if(v)throw Error('basis projection');return c}
let vals=points.map(x=>pow(x,d)^pow(x^1n,d));if(new Set(vals).size!=1||new Set(points.map(String)).size!==points.length)throw Error('original six');
let y=vals[0],iv=(a,b)=>{let t=0n,u=1n,r=b,s=a;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}if(r!=1n)throw Error('inverse');return (t%b+b)%b};
let di=iv(d,mask);let inversePoints=points.map(x=>lm(pow(x,d),pow(y,mask-1n)));let invy=pow(pow(y,mask-1n),di);if(!inversePoints.every(x=>(pow(x,di)^pow(x^1n,di))===invy))throw Error('inverse normalization');
return {dimension:n,modulus_hex:'0x'+mod.toString(16),rows:[[d,points,y],[di,inversePoints,invy]].map(([e,zs,k])=>({exponent:String(e),output_hex:'0x'+proj(k).toString(16),inputs_hex:zs.map(z=>'0x'+proj(z).toString(16))}))}
}throw Error('full generator not found')}
function foldedToBinary(a){const p=a.p,n=4*p,m=2*p,bb=1n<<BigInt(p),bk=bb*bb,sh=BigInt(p),sk=BigInt(m),mk=bk-1n,mb=bb-1n,red=bb|BigInt(a.base_low);
function small(x,y){let r=0n;while(y){if(y&1n)r^=x;x<<=1n;if(x&bb)x^=red;y>>=1n}return r}
function km(x,y){let a=x&mb,b=x>>sh,c=y&mb,d=y>>sh,ac=small(a,c),bd=small(b,d);return (ac^bd)|((small(a^b,c^d)^ac)<<sh)}
function lm(x,y){let u=x&mk,v=x>>sk,s=y&mk,t=y>>sk,us=km(u,s),vt=km(v,t);return (us^km(bb,vt))|((km(u^v,s^t)^us)<<sk)}
function pow(x,e){let r=1n;while(e){if(e&1n)r=lm(r,x);x=lm(x,x);e>>=1n}return r}
const xs=a.inputs.map(BigInt),d=BigInt(a.exponent);if(!xs.every(x=>(pow(x,d)^pow(x^1n,d))===BigInt(a.output)))throw Error('original');
let packet=change(n,lm,pow,d,xs,Array.from({length:64},(_,i)=>bk^BigInt(i+2)));
return {family:'inverse',g:2,h:p,j:a.j,expected_base:String(mk-(1n<<BigInt(2*a.j))),fibre_size:xs.length,...packet}}

const fs=require('fs');const raw=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));console.log(JSON.stringify(raw.map(foldedToBinary),null,2));
