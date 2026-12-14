function search(){
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function add([a,b],[c,d]){let n=a*d+b*c,e=b*d,g=gcd(n,e);return [n/g,e/g]}
function mul([a,b],n){let g=gcd(a*n,b);return [a*n/g,b/g]}
function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
function key(x){return x.filter(v=>v>0).sort((a,b)=>b-a).join(",")}
function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
function integral(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let z=[0n,1n];for(let [v,c] of pol)if(c)z=add(z,[c*rate,rate+v]);return z}
function evaluate(r,q,p,d,a,b,extra){
p=BigInt(p);d=BigInt(d);a=BigInt(a);b=BigInt(b);let missing=new Set([`${r-1},1`,...extra]),ps=parts(r).filter(x=>x.length<=q),rates=new Map;for(let x of ps){let h=x.filter(v=>v===1).length;rates.set(key(x),p**BigInt(x.length)*d**BigInt(r-x.length)*a**BigInt(h)*b**BigInt(r-h))}
let constant=[0n,1n],f=[],g=[];
for(let x of ps){let k=key(x);if(x.length===1||missing.has(k))continue;let rate=rates.get(k),occ=[],abs=[];for(let i=0;i<=x.length;i++){if(i===x.length&&i===q)continue;let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let e=cs.reduce((z,c)=>z+rates.get(c),0n)-rate;if(e<=0n)throw Error("competitor");if(i===x.length)abs=Array(q-x.length).fill(e);else occ.push(e)}
if(x.length===r)for(let j=0;j<=2;j++)f.push(mul(integral(rate,occ.concat(abs.slice(0,j))),fac(r)));
else if(x.length===r-1)for(let j=0;j<=3;j++)g.push(mul(integral(rate,occ.concat(abs.slice(0,3-j))),BigInt(r-1)*fac(r)/2n));
else constant=add(constant,mul(integral(rate,occ.concat(abs)),count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)));
}
let m=Math.floor(q/2),z=q-2*m,c2=n=>n*(n-1)/2,c3=n=>n*(n-1)*(n-2)/6;let ns=[c2(q-z)-m,z*(q-z),c2(z)],ts=[c3(q)-m*(q-2),m*(q-2),0,0];let val=constant;for(let i=0;i<3;i++)val=add(val,mul(f[i],BigInt(ns[i])));for(let i=0;i<4;i++)val=add(val,mul(g[i],BigInt(ts[i])));let den=val[1]*(BigInt(q)**BigInt(r)-BigInt(q));let h=gcd(val[0],den);return [val[0]/h,den/h];
}
let rows=[];for(let r of [6,8,10]){let q=r+2,extra=[Array(r/2).fill(2).join(",")];let best=null,baseline=null,n=0;for(let [p,d] of [[1,4],[1,3],[1,2],[2,3],[3,4],[1,1]])for(let [a,b] of [[1,2],[2,3],[4,5],[1,1],[5,4],[3,2],[2,1]]){let v=evaluate(r,q,p,d,a,b,extra);let floor=v[0]*10n**50n/v[1];if(floor<0n||floor>10n**50n)throw Error("invalid density");n++;if(p===1&&d===2&&a===4&&b===5)baseline=String(floor);if(!best||floor>BigInt(best.floor))best={p,d,a,b,floor:String(floor)}}rows.push({r,q,extra,baseline,best,n})}if(rows[0].baseline!=="55665894370472388379896787594009211039487304212323")throw Error("baseline");let previous=["55665894370472388379896787594009211039487304212324","60375187505586241655635560325162150259838649283528","64531362034097119496147439641216864801383636248001"];rows.forEach((x,i)=>{x.previousUpper=previous[i];if(BigInt(x.best.floor)<=BigInt(previous[i]))throw Error("no strict gain")});return rows}
console.log(JSON.stringify(search(),null,2));
