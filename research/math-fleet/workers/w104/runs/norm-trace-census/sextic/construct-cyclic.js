function model(g,irr,ell,eta) {
const Q=2**g, mask=BigInt(Q-1), step=BigInt(g);
function base(a,b){let c=0;for(let i=0;i<g;i++)if((b>>i)&1)c^=a<<i;for(let i=2*g-2;i>=g;i--)if((c>>>i)&1)c^=irr<<(i-g);return c>>>0}
function km(a,b){let s=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)s[i+j]^=base(a[i],b[j]);s[0]^=base(s[3],ell);s[1]^=base(s[4],ell);return s.slice(0,3)}
function un(x){return Array.from({length:6},(_,i)=>Number((x>>(BigInt(i)*step))&mask))}
function pack(a){return a.reduceRight((x,c)=>(x<<step)^BigInt(c),0n)}
function lm(x,y){const a=un(x),b=un(y), A=a.slice(0,3),B=a.slice(3),C=b.slice(0,3),D=b.slice(3),ac=km(A,C),bd=km(B,D),bc=km(B,C),ad=km(A,D);return pack([...ac.map((z,i)=>z^base(bd[i],eta)),...ad.map((z,i)=>z^bc[i]^bd[i])])}
function pow(x,d){let v=1n;while(d){if(d&1n)v=lm(v,x);x=lm(x,x);d>>=1n}return v}
return {base,km,lm,pow,pack,Q}}
function change(n,lm,pow,d,points,gens) {const q=1n<<BigInt(n),mask=q-1n;const dim=x=>x.toString(2).length-1;
for(let generator of gens) {let table=new Map(),p=1n;
function reduce(v,c){while(v){let row=table.get(dim(v));if(!row)break;v^=row[0];c^=row[1]}return [v,c]}
for(let i=0;i<n;i++){let [v,c]=reduce(p,1n<<BigInt(i));if(!v)break;table.set(dim(v),[v,c]);p=lm(p,generator)}
if(table.size!==n)continue;
let mod=reduce(p,q)[1];function proj(x){let [v,c]=reduce(x,0n);if(v)throw Error('basis projection');return c}
let vals=points.map(x=>pow(x,d)^pow(x^1n,d));if(new Set(vals).size!=1||new Set(points.map(String)).size!=6)throw Error('original six');
let y=vals[0],iv=(a,b)=>{let t=0n,u=1n,r=b,s=a;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}if(r!=1n)throw Error('inverse');return (t%b+b)%b};
let di=iv(d,mask);let inversePoints=points.map(x=>lm(pow(x,d),pow(y,mask-1n)));let invy=pow(pow(y,mask-1n),di);if(!inversePoints.every(x=>(pow(x,di)^pow(x^1n,di))===invy))throw Error('inverse normalization');
return {dimension:n,modulus_hex:'0x'+mod.toString(16),rows:[[d,points,y],[di,inversePoints,invy]].map(([e,zs,k])=>({exponent:String(e),output_hex:'0x'+proj(k).toString(16),inputs_hex:zs.map(z=>'0x'+proj(z).toString(16))}))}
}throw Error('full generator not found')}
function cyclic(g,irr){
const Q=2**g,base=model(g,irr,2,1).base,exp=[1],log=[-1,0];for(let i=1;i<Q-1;i++){let z=base(exp[i-1],2);if(log[z]!=null&&log[z]>=0)throw Error('not primitive');log[z]=i;exp.push(z)}
function inv(x){return exp[(Q-1-log[x])%(Q-1)]}
const sq=x=>base(x,x),art=new Map;for(let u=0;u<Q;u++)art.set(sq(u)^u,u);let eta=1;while(art.has(eta))eta++;
const q=BigInt(Q)**3n,M=q*q-1n,shift=BigInt(g),mask=BigInt(Q-1),pack=vs=>vs.reduceRight((x,c)=>(x<<shift)|BigInt(c),0n),un=x=>Array.from({length:6},(_,i)=>Number((x>>(BigInt(i)*shift))&mask));
for(let s=2;s<Q;s++){let delta=s^1,P=sq(s)^s^1;if(!P)continue;let f=base(delta,inv(P)),h=inv(s)^base(s,inv(P));if(!art.has(f)||art.has(h))continue;
let PP=base(delta,P);if(Array.from({length:Q},(_,i)=>i).some(t=>(base(sq(t),t)^base(P,t)^PP)===0))continue;
let C=base(s,inv(P)),B=base(C,delta);
function km(a,b){let v=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)v[i+j]^=base(a[i],b[j]);for(let i=4;i>=3;i--){v[i-2]^=base(P,v[i]);v[i-3]^=base(PP,v[i])}return v.slice(0,3)}
function lm(x,y){let a=un(x),b=un(y),A=a.slice(0,3),V=a.slice(3),C=b.slice(0,3),D=b.slice(3),ac=km(A,C),bd=km(V,D),bc=km(V,C),ad=km(A,D);return pack([...ac.map((z,i)=>z^base(bd[i],eta)),...ad.map((z,i)=>z^bc[i]^bd[i])])}
function pow(x,k){let r=1n;while(k){if(k&1n)r=lm(r,x);x=lm(x,x);k>>=1n}return r}
let a=pack([0,C,0,0,0,0]),b=lm(lm(a,a)^lm(BigInt(C),a),BigInt(inv(B)));let j=pow(a,BigInt(Q)**2n)===b?1:pow(a,BigInt(Q))===b?2:0;if(!j)throw Error('cyclic orientation');
let val=1^sq(base(sq(s),inv(P))),u=art.get(val);if(u==null)throw Error('trace one');let norm=base(delta,u),zk=base(norm,inv(sq(s)))^eta;if(!art.has(zk))throw Error('trace two');let z=base(s,art.get(zk)), x=a^pack([z,0,0,s,0,0]);
let d=(q-1n)-(BigInt(Q)**BigInt(j));d+=(q-1n)*(((1n-d)*(q/2n)%(q+1n)+q+1n)%(q+1n));let pts=[];for(let h=0;h<3;h++){let v=pow(x,BigInt(Q)**BigInt(2*h));pts.push(v,v^1n)}
let packet=change(6*g,lm,pow,d,pts,Array.from({length:35},(_,i)=>pack([i%Q,1,0,1,1,0])));if(j===2)packet.rows.reverse();return {s,P,orientation:j,packet}}
return null}
for(const [g,mod] of [[4,19],[5,37],[7,131],[8,285],[9,529],[10,1033],[11,2053]]) {const r=cyclic(g,mod); if(!r)throw Error("missing witness");console.log(JSON.stringify({g,...r}));}
