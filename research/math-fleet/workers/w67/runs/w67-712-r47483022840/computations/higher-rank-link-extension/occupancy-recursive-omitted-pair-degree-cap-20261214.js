function replay(){
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function add([a,b],[c,d]){let n=a*d+b*c,e=b*d,g=gcd(n,e);return [n/g,e/g]}
function mul([a,b],n){let g=gcd(a*n,b);return [a*n/g,b/g]}
function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
function key(x){return x.filter(v=>v>0).sort((a,b)=>b-a).join(",")}
function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
function integral(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let z=[0n,1n];for(let [v,c] of pol)if(c)z=add(z,[c*rate,rate+v]);if(z[0]<0n||z[0]>z[1])throw Error("probability");return z}
function coefficients(r,q,p,d,a,b,extra){
p=BigInt(p);d=BigInt(d);a=BigInt(a);b=BigInt(b);let missing=new Set([`${r-1},1`,...extra]),ps=parts(r).filter(x=>x.length<=q),rates=new Map;for(let x of ps){let h=x.filter(v=>v===1).length;rates.set(key(x),p**BigInt(x.length)*d**BigInt(r-x.length)*a**BigInt(h)*b**BigInt(r-h))}
let constant=[0n,1n],f=[],g=[];
for(let x of ps){let k=key(x);if(x.length===1||missing.has(k))continue;let rate=rates.get(k),occ=[],abs=[];for(let i=0;i<=x.length;i++){if(i===x.length&&i===q)continue;let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let e=cs.reduce((z,c)=>z+rates.get(c),0n)-rate;if(e<=0n)throw Error("competitor");if(i===x.length)abs=Array(q-x.length).fill(e);else occ.push(e)}
if(x.length===r)for(let j=0;j<=2;j++)f.push(mul(integral(rate,occ.concat(abs.slice(0,j))),fac(r)));
else if(x.length===r-1)for(let j=0;j<=3;j++)g.push(mul(integral(rate,occ.concat(abs.slice(0,3-j))),BigInt(r-1)*fac(r)/2n));
else constant=add(constant,mul(integral(rate,occ.concat(abs)),count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)));
}
let all=[constant,...f,...g],den=all.reduce((z,[n,d])=>z*d/gcd(z,d),1n),vals=all.map(([n,d])=>n*(den/d));return {C:vals[0],F:vals.slice(1,4),G:vals.slice(4),den:den*(BigInt(q)**BigInt(r)-BigInt(q))}
}
const c2=n=>n*(n-1n)/2n,c3=n=>n*(n-1n)*(n-2n)/6n;
function check(r,p,d,a,b,extra){let q=BigInt(r+2),{C,F,G,den}=coefficients(r,Number(q),p,d,a,b,extra),D=G[2]-2n*G[1]+G[0],E=G[3]-3n*G[2]+3n*G[1]-G[0],L=-F[0]+(q-2n)*(G[1]-G[0]);if(D<0n||E<0n)throw Error("sign");
function base(v){let z=q-v;return C+c2(v)*F[0]+z*v*F[1]+c2(z)*F[2]+c3(q)*G[0]}
function score(v,m,w,t){return base(v)+m*L+w*D+t*E}
let best=null;for(let v=0n;v<=q;v++){if(v===1n)continue;for(let [m,w,t,family] of [[(v+1n)/2n,v%2n,0n,"sparse"],[c2(v),v*c2(v-1n),c3(v),"clique"]]){if(v===0n&&family==="clique")continue;let s=score(v,m,w,t);if(best===null||s>best.s)best={v,m,w,t,s,family}}}
let fails=[],checked=0,eq=[],maxOther=null;for(let v=0n;v<=q;v++){if(v===1n)continue;for(let m=(v+1n)/2n;m<=c2(v);m++){let h=2n*m-v,W=0n;if(h>0n){let cap=v-2n;W=(h/cap)*c2(cap+1n)+c2(h%cap+1n);let x=c2(m);if(x<W)W=x}
let T=W/3n,upper=score(v,m,W,T);checked++;if(upper>best.s)fails.push([Number(v),Number(m),String(upper-best.s)]);else if(upper===best.s)eq.push([Number(v),Number(m)]);else if(maxOther===null||upper>maxOther)maxOther=upper;
}}
return {r,q:Number(q),p,d,a,b,extra,best:{v:Number(best.v),m:Number(best.m),w:Number(best.w),t:Number(best.t),family:best.family,floor:String(best.s*10n**50n/den)},checked,eq,fails,strictGapFloor:maxOther===null?null:String((best.s-maxOther)*10n**50n/den),coefficients:{C:String(C),F:F.map(String),G:G.map(String),den:String(den),D:String(D),E:String(E),L:String(L)}}
}
let rows=[[6,1,3,1,1],[8,1,3,5,4],[10,1,3,5,4],[5,1,3,1,1],[7,1,3,5,4],[9,1,3,5,4],[11,1,3,5,4]].map(([r,p,d,a,b])=>check(r,p,d,a,b,[r%2?[3,...Array((r-3)/2).fill(2)].join(","):Array(r/2).fill(2).join(",")]));
let prev=["55721539633206722224531585862751603984084892643409","60629413797645577744398636217317377724773512905039","64725566908993633288832047879246893471087711697638"];for(let i=0;i<3;i++)if(rows[i].best.floor!==prev[i]||rows[i].fails.length||rows[i].eq.length!==1)throw Error("even baseline/optimum");
if(BigInt(rows[4].best.floor)<=57881938019337728207719251242859905693609369588618n)throw Error("rank 7 no gain");
return rows
}
console.log(JSON.stringify(replay(),null,2));
