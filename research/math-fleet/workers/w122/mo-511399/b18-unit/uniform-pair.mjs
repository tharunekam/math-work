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
 for(let n=61;;n+=2){let prime=true;for(let d=3;d*d<=n;d+=2)if(n%d===0){prime=false;break;}if(!prime)continue;const q=BigInt(n);if(z.at(-1)%q===0n)continue;let r=[];for(let i=0n;i<q;i++)if(ev(z,i)%q===0n)r.push(i);if(r.some(i=>ev(der,i)%q===0n))continue;P=q;res=r;break;}
 const H=abs(z[0])>abs(z.at(-1))?abs(z[0]):abs(z.at(-1)),target=2n*H*H;for(const start of res){let r=start,m=P,inv=1n,rp=mod(ev(der,r),P);while(inv*rp%P!==1n)inv++;while(m<=target){r+=m*mod(-ev(z,r)/m*inv,P);m*=P;}
 let x=m,y=r,h=0n,k=1n;while(y>H){const t=x/y;[x,y]=[y,x-t*y];[h,k]=[k,h-t*k];}if(!k||abs(k)>H)continue;const q=rat(y,k);if(!at(p,q).a)zeros.push(q);}
 return zeros;}
function allLines(){const q=n=>rat(BigInt(n)),c=n=>[q(n)],Z=[zero,one],B2=pmul(Z,Z),T=psum(B2,c(-4)),M=pmul(Z,T);const mm=scale(M,rat(1n,8n)),f=(n,d=[one])=>{n=trim(n);d=trim(d);if(!d.length)throw Error('rational denominator');const h=pgcd(n,d);return {n:pdiv(n,h)[0],d:pdiv(d,h)[0]};},sum=(a,b)=>f(psum(pmul(a.n,b.d),pmul(b.n,a.d)),pmul(a.d,b.d)),product=(a,b)=>f(pmul(a.n,b.n),pmul(a.d,b.d)),quot=(a,b)=>f(pmul(a.n,b.d),pmul(a.d,b.n)),minus=(a,b)=>sum(a,f(scale(b.n,q(-1)),b.d)),z=f([]),e=f(c(1)),two=f(c(2));const pp=(a,b)=>{const r=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=sum(r[i+j],product(a[i],b[j]));return r;};
const H=scale(T,rat(1n,8n)),U=scale(pmul(Z,psum(Z,c(-2))),rat(1n,8n)),V=scale(pmul(Z,psum(Z,c(2))),rat(1n,8n));
const C=[c(8),scale(psum(B2,c(-1)),q(3)),scale(pmul(mm,Z),q(3)),pmul(mm,mm)].map(a=>f(a));
const rows=[];for(const [name,R] of [['hh',H],['hu',U],['hv',V]]){const u=f(pmul(H,R)),v=f(psum(H,R)),X=[v,u],onePlusBX=[e,...X],onePlusCX=pp(C,X);onePlusCX[0]=sum(onePlusCX[0],e);const F=pp(onePlusBX,onePlusCX),g=product(f(mm),u),twice=product(two,g),a=quot(F[5],twice),b=quot(minus(F[4],product(a,a)),twice),c0=quot(minus(F[3],product(two,product(a,b))),twice),G=[c0,b,a,g],G2=pp(G,G),res=[0,1,2].map(i=>minus(F[i],G2[i]).n),nonzero=res.filter(z=>z.length);let gcdPoly=nonzero.length?nonzero.reduce(pgcd):[];const zr=gcdPoly.length?iroot(gcdPoly):[];rows.push({name,degree:res.map(z=>z.length-1),gcd:gcdPoly.map(fmt),rationalRoots:zr.map(fmt),positive:zr.filter(z=>z.a>2n*z.b).map(fmt)});}return rows;}
function groupIdentities(){const q=n=>rat(BigInt(n)),c=n=>[q(n)],Z=[zero,one],Z2=pmul(Z,Z),subp=(a,b)=>psum(a,scale(b,q(-1))),D=subp(Z2,c(4)),M=pmul(Z,D),a2=scale(subp(Z2,c(1)),q(3)),a4=scale(pmul(Z,M),q(3)),a6=pmul(M,M),T=scale(D,q(-1)),r=pmul(Z,subp(c(2),Z)),s=pmul(Z,subp(c(-2),Z));let checks=0;const check=(a,b)=>{if(trim(subp(a,b)).length)throw Error('group law identity');checks++;};const curve=(x,y)=>check(pmul(y,y),psum(psum(pmul(pmul(x,x),x),pmul(a2,pmul(x,x))),psum(pmul(a4,x),a6)));curve([zero],M);for(const x of [T,r,s])curve(x,x);
const tangent=psum(psum(scale(pmul(T,T),q(3)),scale(pmul(a2,T),q(2))),a4);check(tangent,scale(T,q(6)));check(subp(subp(c(9),a2),scale(T,q(2))),T);
for(const [v,sl,X] of [[M,psum(Z,c(1)),r],[scale(M,q(-1)),subp(c(1),Z),s]]){check(subp(v,T),pmul(sl,scale(T,q(-1))));check(subp(subp(pmul(sl,sl),a2),T),X);check(subp(pmul(sl,subp(T,X)),T),X);}
return checks;}
console.log(JSON.stringify({groupIdentities:groupIdentities(),lines:allLines()},null,2));
