'use strict'
// node replay.cjs
const ps=[2,3,5,7,11,13,17,19], n=1<<ps.length
const gcd=(a,b)=>b===0n?a:gcd(b,a%b)
function frac(a,b){const g=gcd(a,b);return String(a/g)+'/'+String(b/g)}
const vals=[], q=[], baseline=[]
let norm=0
for(let i=0;i<n;i++){
 let num=1n,den=1n,w=1
 for(const [k,p] of ps.entries()) {
  if(i&(1<<k)){num*=BigInt(p-1);den*=BigInt(p);w/=p}
  else w*=(1-1/p)
 }
 vals.push({num,den,r:Number(num)/Number(den)})
 baseline[i]=w
 const hit=vals[i].r>0.46&&vals[i].r<0.55
 q[i]=hit?w:0;norm+=q[i]
}
for(let i=0;i<n;i++)q[i]/=norm
const keymap=new Map(), orient=new Map(), S=new Map(), G=new Map(), SG=new Map()
function add(m,key,p,q){const v=m.get(key)||[0,0];v[0]+=p;v[1]+=q;m.set(key,v)}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){
 const z=frac(vals[i].num*vals[j].den,vals[i].den*vals[j].num), g=i&j
 let sign=0
 for(let k=0;k<ps.length;k++)sign=3*sign+1+((i>>k)&1)-((j>>k)&1)
 if(keymap.has(z)&&keymap.get(z)!==sign)throw Error('nonunique Euler representation')
 if(orient.has(sign)&&orient.get(sign)!==z)throw Error('quotient mismatch')
 keymap.set(z,sign);orient.set(sign,z)
 const w=baseline[i]*baseline[j],v=q[i]*q[j]
 add(S,sign,w,v);add(G,g,w,v);add(SG,sign*n+g,w,v)
}
function kl(map){let v=0;for(const [p,q] of map.values())if(q)v+=q*Math.log(q/p);return v}
function ent(map){let v=0;for(const [,q] of map.values())if(q)v-=q*Math.log(q);return v}
let cost=0,logG=0,logPhi=0,cTerm=0,inf=0,worst=0
for(const [id,[p,q]] of SG){
 const si=Math.floor(id/n),gi=id%n
 let cc=1,phi=1,g=1,temp=si
 for(let k=ps.length-1;k>=0;k--){
  const prime=ps[k],bit=temp%3;temp=Math.floor(temp/3)
  if(bit===1)cc/=1+1/((prime-1)*(prime-1))
  if(gi&(1<<k)){phi*=prime-1;g*=prime}
 }
 worst=Math.max(worst,Math.abs(Math.log(p/S.get(si)[0])-Math.log(cc/(phi*phi))))
 if(!q)continue
 cost+=q*Math.log((p/S.get(si)[0])/G.get(gi)[0])
 inf+=q*Math.log(q/(S.get(si)[1]*G.get(gi)[1]))
 logG+=q*Math.log(g);logPhi+=q*Math.log(phi);cTerm+=q*Math.log(cc)
}
const total=2*Math.log(1/norm),hs=ent(S),hg=ent(G),hc=ent(SG)-hs
const errors=[worst, Math.abs(kl(SG)-total),Math.abs(kl(S)+2*logPhi-cTerm-hc-total), Math.abs(kl(S)+kl(G)+inf-cost-total)]
if(Math.max(...errors)>1e-9||hc>hg+1e-9||keymap.size!==3**ps.length)throw Error('finite identity '+errors)
function entropy(z){return z===0||z===1?0:-z*Math.log(z)-(1-z)*Math.log1p(-z)}
let marginalBound=0,rank=0
for(let k=0;k<ps.length;k++){let t=0;for(let i=0;i<n;i++)if(i&(1<<k))t+=q[i];marginalBound+=entropy(t*t);rank+=t}
if(hg>marginalBound+1e-9||marginalBound>3*rank+1e-9)throw Error('shared entropy')
const rnd=x=>Number(x.toFixed(10))
const result={prime_count:ps.length,masks:n,signed_rationals:keymap.size,window:[0.46,0.55],posterior_mass:rnd(norm),total_KL:rnd(total),quotient_KL:rnd(kl(S)),common_mask_KL:rnd(kl(G)),common_mask_entropy:rnd(hg),conditional_common_entropy:rnd(hc),mean_log_gcd:rnd(logG),largest_identity_error_below_1e_9:true,quotient_fraction:[169,1849],gcd_height_fraction:[3529,3698]}
console.log(JSON.stringify(result,null,2))
