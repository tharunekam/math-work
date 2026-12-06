function classify(Bnum,Bden,startPrime){
const abs=a=>a<0n?-a:a;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
function rat(a,b=1n){if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return {a:a/g,b:b/g}}
const add=(u,v)=>rat(u.a*v.b+u.b*v.a,u.b*v.b),sub=(u,v)=>rat(u.a*v.b-u.b*v.a,u.b*v.b),mul=(u,v)=>rat(u.a*v.a,u.b*v.b),div=(u,v)=>rat(u.a*v.b,u.b*v.a);
const zero=rat(0n),one=rat(1n),coeff=(p,j)=>p[j]??zero;
const psum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(coeff(p,i),coeff(q,i)));
function pmul(p,q){const r=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return r}
const at=(p,t)=>p.reduceRight((u,v)=>add(mul(u,t),v),zero),diff=p=>p.slice(1).map((v,i)=>mul(v,rat(BigInt(i+1))));
const fmt=z=>z.b===1n?String(z.a):z.a+'/'+z.b;
function isqrt(n){if(n<2n)return n;let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(z+n/z)>>1n;if(t>=z)return z;z=t;}}
function sqrtRat(z){if(z.a<0n)return null;const a=isqrt(z.a),b=isqrt(z.b);return a*a===z.a&&b*b===z.b?rat(a,b):null;}

const neg=t=>rat(-t.a,t.b),scale=(p,s)=>p.map(t=>mul(t,s)),trim=p=>{const t=[...p];while(t.length&&!t.at(-1).a)t.pop();return t;};
function pdiv(a,b){let r=trim(a);if(!b.length)throw Error('division zero');const q=Array(Math.max(0,a.length-b.length+1)).fill(zero);while(r.length>=b.length){const k=r.length-b.length,c=div(r.at(-1),b.at(-1));q[k]=c;for(let i=0;i<b.length;i++)r[k+i]=sub(r[k+i],mul(c,b[i]));r=trim(r);}return [trim(q),r];}
function monic(p){return p.length?scale(p,div(one,p.at(-1))):[];}
function pgcd(a,b){const to=p=>{const v=trim(p);return v.length?primitive(v):[];};let x=to(a),y=to(b);while(y.length){while(x.length>=y.length){const i=x.length-y.length,u=x.at(-1),v=y.at(-1);for(let k=0;k<x.length;k++)x[k]=v*x[k]-(k>=i?u*y[k-i]:0n);while(x.length&&!x.at(-1))x.pop();if(x.length){const g=x.reduce(gcd,0n);x=x.map(j=>j/g);}}[x,y]=[y,x];}return monic(x.map(t=>rat(t)));}
function primitive(p){const d=p.reduce((a,z)=>a/gcd(a,z.b)*z.b,1n),v=p.map(z=>z.a*(d/z.b)),h=v.reduce(gcd,0n);return v.map(z=>z/h);}
function oddPart(p){let c=pgcd(p,diff(p)),w=pdiv(p,c)[0],j=1,ans=0;while(w.length>1){const h=pgcd(w,c),z=pdiv(w,h)[0];if(j%2)ans+=z.length-1;c=pdiv(c,h)[0];w=h;j++;}return ans;}
function determinant(a){const v=a.map(row=>row.slice());let ans=one;for(let j=0;j<v.length;j++){let r=j;while(r<v.length&&!v[r][j].a)r++;if(r===v.length)return zero;if(r!==j){[v[r],v[j]]=[v[j],v[r]];ans=neg(ans);}const t=v[j][j];ans=mul(ans,t);for(let i=j+1;i<v.length;i++){if(!v[i][j].a)continue;const h=div(v[i][j],t);for(let k=j+1;k<v.length;k++)v[i][k]=sub(v[i][k],mul(h,v[j][k]));}}return ans;}
function resultant(f,g,n,m){const rows=[];for(let j=0;j<m;j++)rows.push(Array.from({length:n+m},(_,k)=>coeff(f,k-j)));for(let j=0;j<n;j++)rows.push(Array.from({length:n+m},(_,k)=>coeff(g,k-j)));return determinant(rows);}
function interpolate(vals){let p=[],base=[one],v=[...vals],d=1n;for(let j=0;v.length;j++){p=psum(p,scale(base,div(v[0],rat(d))));v=v.slice(1).map((r,i)=>sub(r,v[i]));base=pmul(base,[rat(-BigInt(j)),one]);d*=BigInt(j+1);}return trim(p);}
const mod=(a,m)=>(a%m+m)%m;
function iroot(poly){let p=trim(poly);if(!p.length)throw Error('identically singular pencil');if(p.length<2)return [];p=pdiv(p,pgcd(p,diff(p)))[0];let z=primitive(p),zeros=[];if(z[0]===0n){zeros.push(zero);z=z.slice(1);}if(z.length<2)return zeros;
 const ev=(a,t)=>a.reduceRight((v,u)=>v*t+u,0n),der=z.slice(1).map((a,i)=>a*BigInt(i+1));let P,res;
 for(let n=startPrime;;n+=2){let prime=true;for(let d=3;d*d<=n;d+=2)if(n%d===0){prime=false;break;}if(!prime)continue;const q=BigInt(n);if(z.at(-1)%q===0n)continue;let r=[];for(let i=0n;i<q;i++)if(ev(z,i)%q===0n)r.push(i);if(r.some(i=>ev(der,i)%q===0n))continue;P=q;res=r;break;}
 const H=abs(z[0])>abs(z.at(-1))?abs(z[0]):abs(z.at(-1)),target=2n*H*H;for(const start of res){let r=start,m=P,inv=1n,rp=mod(ev(der,r),P);while(inv*rp%P!==1n)inv++;while(m<=target){r+=m*mod(-ev(z,r)/m*inv,P);m*=P;}
 let x=m,y=r,h=0n,k=1n;while(y>H){const t=x/y;[x,y]=[y,x-t*y];[h,k]=[k,h-t*k];}if(!k||abs(k)>H)continue;const q=rat(y,k);if(!at(p,q).a)zeros.push(q);}
 return zeros;}
const modelParameter=rat(Bnum,Bden),eight=rat(8n),bp=mul(modelParameter,modelParameter),T=sub(bp,rat(4n)),M=div(mul(modelParameter,T),eight),A=[eight],B=[zero,one],C=[eight,mul(rat(3n),sub(bp,one)),mul(rat(3n),mul(M,modelParameter)),mul(M,M)],Q=scale(C.slice(1),div(one,C[3])),fixedHeights=[div(mul(modelParameter,sub(modelParameter,rat(2n))),eight),div(T,eight),div(mul(modelParameter,add(modelParameter,rat(2n))),eight)],rv=[zero,eight,...fixedHeights.map(h=>div(rat(-1n),h))],val=[rat(-1n,8n),rat(-1n,8n),...fixedHeights];
const factors=x=>[A,B,C].map(g=>psum(pmul(g,x),[one]));
function twoCollision(){const strata=[],fixed=[],survivors=new Map;
function inspect(x,kind){if(x.length<3||x[2].a<=0n)return;const F=factors(x).reduce(pmul),deg=oddPart(F);if(deg<=2)survivors.set(x.map(fmt).join(','),{x:x.map(fmt),degree:deg,kind});}
const pc=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const slope=div(sub(val[i],val[j]),sub(rv[i],rv[j])),base=[sub(val[i],mul(rv[i],slope)),slope],P=pmul([neg(rv[i]),one],[neg(rv[j]),one]);pc.push({label:[i,j],base,P});}pc.push({label:['Q'],base:[rat(-1n,8n)],P:Q});
for(const {label,base,P} of pc){const all=new Map;for(const [i,g] of [A,B,C].entries()){const n=g.length+1,vals=[];for(let l=0;l<=2*n-1;l++){const x=psum(base,scale(P,rat(BigInt(l)))),p=psum(pmul(g,x),[one]);vals.push(resultant(p,diff(p),n,n-1));}const D=interpolate(vals),roots=iroot(D);for(const r of roots)all.set(fmt(r),r);strata.push({label,factor:i,degree:D.length-1,roots:roots.map(fmt)});}
for(const z of all.values())inspect(psum(base,scale(P,z)),label);
for(let i=0;i<5;i++){const d=at(P,rv[i]);if(!d.a)continue;const z=div(sub(val[i],at(base,rv[i])),d),x=psum(base,scale(P,z));fixed.push({label,i,x:x.map(fmt)});inspect(x,[...label,i]);}}
return {strata,fixed,survivors:[...survivors.values()]};}
function lowCollision(){
const inputs=[],out=new Map,seen=new Map,from=[n=>rat(BigInt(n))],n=t=>rat(BigInt(t)),sqr=t=>mul(t,t),lin=r=>[neg(r),one],quad=r=>pmul(lin(r),lin(r));
function check(name,deg,formula,exception=()=>false){
 const pol=[];for(let k=0;k<=9*deg;k++){
 const {D,N}=formula(n(k)),f=psum(pmul(C,N),[D]);pol.push(resultant(f,diff(f),5,4));}
 const disc=interpolate(pol),roots=iroot(disc),hit=[];for(const t of roots){if(exception(t))continue;const {D,N}=formula(t);if(!D.a)continue;const x=trim(scale(N,div(one,D)));if(x.length!==3||x[2].a<=0n)continue;const id=x.map(fmt).join(',');let d=seen.get(id);if(d===undefined){d=oddPart(factors(x).reduce(pmul));seen.set(id,d);}hit.push([fmt(t),d]);if(d<=2)out.set(id,{x:x.map(fmt),degree:d,name});}
 inputs.push({name,bound:9*deg,discDegree:disc.length-1,roots:roots.map(fmt),tested:hit});}
check('no-collisions-A-and-B-double',4,d=>{const d2=sqr(d),d3=mul(d,d2);return {D:mul(n(8),mul(d3,sub(d,n(8)))),N:[mul(n(16),mul(d2,sub(n(9),d))),mul(n(8),mul(d,sub(d,n(12)))),n(16)]};});
for(let i=0;i<5;i++){const r=rv[i],h=val[i];if(i<2){check('A-double-shared-'+i,1,U=>({D:n(8),N:psum(scale(quad(r),mul(n(8),U)),[n(-1)])}));}
 else{check('A-double-shared-'+i,2,t=>{const z=sqr(sub(r,t));return {D:mul(n(8),z),N:psum(scale(quad(t),add(mul(n(8),h),one)),[neg(z)])};});}
 check('B-double-shared-'+i,4,d=>{const d2=sqr(d),e=sqr(sub(r,d)),K=sub(add(mul(h,d2),mul(n(2),d)),r);return {D:mul(d2,e),N:psum(scale(quad(d),K),scale([neg(mul(n(2),d)),one],e))};});
 if(r.a&&add(mul(r,h),one).a===0n)check('B-double-at-shared-'+i,1,U=>({D:sqr(r),N:psum(scale(quad(r),mul(U,sqr(r))),[neg(mul(n(2),r)),one])}));}
return {systems:inputs,distinctCandidates:seen.size,survivors:[...out.values()]};}
return {high:twoCollision(),low:lowCollision()};}
const canon=r=>r.high.strata.map(z=>z.roots.slice().sort().join(',')).concat(r.low.systems.map(z=>z.roots.slice().sort().join(',')));const models=process.argv.length>2?[[BigInt(process.argv[2]),BigInt(process.argv[3]??1)]]:[[6n,1n],[18n,1n]];for(const [p,q] of models){if(q<=0n||p<=2n*q)throw Error('parameter must exceed two');const a=classify(p,q,7),b=classify(p,q,61);if(JSON.stringify(canon(a))!==JSON.stringify(canon(b)))throw Error('rational root replay');console.log(JSON.stringify({parameter:p+'/'+q,result:a}));}
