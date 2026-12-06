const abs=a=>a<0n?-a:a;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
function rat(a,b=1n){if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return {a:a/g,b:b/g}}
const add=(u,v)=>rat(u.a*v.b+u.b*v.a,u.b*v.b),sub=(u,v)=>rat(u.a*v.b-u.b*v.a,u.b*v.b),mul=(u,v)=>rat(u.a*v.a,u.b*v.b),div=(u,v)=>rat(u.a*v.b,u.b*v.a);
const zero=rat(0n),one=rat(1n),coeff=(p,j)=>p[j]??zero;
const psum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(coeff(p,i),coeff(q,i)));
function pmul(p,q){const r=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return r}
const at=(p,t)=>p.reduceRight((u,v)=>add(mul(u,t),v),zero),diff=p=>p.slice(1).map((v,i)=>mul(v,rat(BigInt(i+1))));
const fmt=z=>z.b===1n?String(z.a):z.a+'/'+z.b;
function allFixedCoefficients(mark){
 const P=mark.p.map(BigInt),den=BigInt(mark.d),d=P.length-1;if(d<1||d%2)return null;const lead=P[d],n=d/2,v=Array(n+1).fill(zero);v[n]=rat(lead);
 for(let j=n-1;j>=0;j--){let t=rat(P[n+j]*lead);for(let i=j+1;i<n;i++)t=sub(t,mul(v[i],v[n+j-i]));v[j]=div(t,rat(2n*lead));}
 for(let h=n-1;h>=1;h--){let t=rat(P[h]*lead);for(let j=0;j<=h;j++)t=sub(t,mul(v[j],v[h-j]));if(t.a)return null;}
 const K=sub(rat(P[0]*lead),mul(v[0],v[0]));if(K.a>=0n)return null;
 const a=div(rat(-lead*den),K);if(a.b!==1n)return {rational:fmt(a),normalizedNegativeConstant:fmt(K)};return {integer:fmt(a),normalizedNegativeConstant:fmt(K)};
}

import {enumerate} from './polynomial-cover.mjs';
function generateMarks(points,unit,steps){
const trim=p=>{let q=[...p];while(q.length>1&&!q.at(-1))q.pop();return q},add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));function mul(p,q){const a=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]+=p[i]*q[j];return trim(a);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}function f(p,d=1n){const a=trim(p),g=a.reduce((t,k)=>gcd(t,k),d);return {p:a.map(v=>v/g),d:d/g}}const sum=(a,b,s=1n)=>f(add(mul([b.d],a.p),mul([a.d*s],b.p)),a.d*b.d),prod=(a,b)=>f(mul(a.p,b.p),a.d*b.d);
const U=f(unit.ur.map(BigInt),8n),V=f(unit.vr.map(BigInt),8n),C=f([8n,106n,432n,576n]),two=f([2n]),four=f([4n]),j0=f([1n]);
const U2=sum(prod(two,prod(U,U)),j0,-1n),V2C=prod(four,prod(prod(V,V),C)),UV=prod(four,prod(U,V)),twice=prod(two,U2),offset=prod(two,V2C);const seen=new Set(),out=[];
for(let i=0;i<points.length;i++){const x=f(points[i].x.map(BigInt)),y=f(points[i].y.map(BigInt));for(const s of [-1,1]){let a=x,b=sum(sum(prod(U2,x),V2C),prod(UV,y),BigInt(s));for(let k=1;k<=steps;k++){const key=b.p.join(',')+'/'+b.d;if(!seen.has(key)){seen.add(key);out.push({seed:i,sign:s,step:k,p:b.p.map(String),d:String(b.d)});}const c=sum(sum(prod(twice,b),a,-1n),offset);a=b;b=c;}}}return out;}
const problem=enumerate(),seeds=[{x:['0'],y:['1']},...problem.points];
const marks=[...problem.points.map(z=>({p:z.x,d:'1'})),...generateMarks(seeds,problem.unit,6)];
const hits=marks.filter(z=>allFixedCoefficients(z)!==null);
if(hits.length)throw Error('Unexpected square after a positive constant rescaling');
console.log(JSON.stringify({presentations:marks.length,eligibleEvenDegree:marks.filter(z=>z.p.length>1&&z.p.length%2===1).length,hits}));
