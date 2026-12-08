'use strict';
const S=require('./two-fresh-samples.js');
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function scalar(x=0n,y=0n,d=1n){x=BigInt(x);y=BigInt(y);d=BigInt(d);if(!d)throw Error('zero denominator');const h=gcd(gcd(x,y),d)*(d<0n?-1n:1n);return [x/h,y/h,d/h];}
const n=scalar,eq=(p,q)=>p[0]===q[0]&&p[1]===q[1]&&p[2]===q[2],add=(p,q)=>n(p[0]*q[2]+q[0]*p[2],p[1]*q[2]+q[1]*p[2],p[2]*q[2]),neg=p=>[-p[0],-p[1],p[2]],sub=(p,q)=>add(p,neg(q)),scale=(p,v)=>n(p[0]*BigInt(v),p[1]*BigInt(v),p[2]),mul=(p,q,m=0n)=>n(p[0]*q[0]+m*p[1]*q[1],p[0]*q[1]+p[1]*q[0],p[2]*q[2]);
function div(p,q){if(q[1])throw Error('a scalar divisor was expected');return n(p[0]*q[2],p[1]*q[2],p[2]*q[0]);}
function sqrtInt(a){if(a<0n)return null;if(a<2n)return a;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));for(;;){const y=(x+a/x)/2n;if(y>=x)return x*x===a?x:null;x=y;}}
function base(an,C,D){const a=BigInt(an),c=n(C,0,D),pins=[[0n,0n],[1n,0n],[a,0n],[0n,1n],[0n,a]],rho=[n(0),n(1),n(a*a),n(1),n(a*a)],L=[n(1),n(a*a),n((a-1n)**2n),sub(n(2),scale(c,2)),sub(n(1n+a*a),scale(c,2n*a)),scale(sub(n(2),scale(c,2)),a*a)],h=scale(sub(n(1),mul(c,c)),4);if(new Set(L.map(v=>v.join())).size!==6||h[0]<=0n)throw Error('invalid rational host');return {a,c,pins,rho,L,h};}
function dot(x,y,u,v){return add(scale(x,u),scale(y,v));}
function norm(X,Y,c,m){return sub(add(mul(X,X,m),mul(Y,Y,m)),mul(scale(c,2),mul(X,Y,m),m));}
function anchored(G,w){const {a,c,pins,L,rho,h}=G,rows=[];for(let i=0;i<5;i++)for(let j=0;j<i;j++)if(w[i]===w[j]||w[i]<6&&w[j]<6){const d=sub(sub(rho[i],rho[j]),w[i]<6?sub(L[w[i]],L[w[j]]):n(0));rows.push([pins[i][0]-pins[j][0],pins[i][1]-pins[j][1],d]);}
 const [u,v,d]=rows[0],sol=[];for(const [s,t,e]of rows){const det=u*t-v*s;if(det){sol.push([div(sub(scale(d,t),scale(e,v)),n(det)),div(sub(scale(e,u),scale(d,s)),n(det)),0n]);break;}}
 if(!sol.length){const i=w.findIndex(k=>k<6);if(i<0)throw Error('no old circle on a rank-one word');let X0,X1,Y0,Y1;if(v){X0=n(0);X1=n(1);Y0=div(d,n(v));Y1=n(-u,0,v);}else{X0=div(d,n(u));X1=n(0);Y0=n(0);Y1=n(1);}
 const [i0,i1]=pins[i],A=norm(X1,Y1,c,0n),B=sub(sub(scale(add(mul(X0,X1),mul(Y0,Y1)),2),mul(scale(c,2),add(mul(X0,Y1),mul(X1,Y0)))),mul(h,dot(X1,Y1,i0,i1))),C=add(norm(X0,Y0,c,0n),mul(h,sub(sub(rho[i],L[w[i]]),dot(X0,Y0,i0,i1))));
 const disc=sub(mul(B,B),scale(mul(A,C),4)),m=disc[0]*disc[2],s=sqrtInt(m),roots=s===null?[n(0,1,disc[2]),n(0,-1,disc[2])]:s?[n(s,0,disc[2]),n(-s,0,disc[2])]:[n(0)];
 for(const d of roots){const t=div(sub(d,B),scale(A,2));sol.push([add(X0,mul(X1,t)),add(Y0,mul(Y1,t)),s===null?m:0n]);}}
 const out=[];for(const [X,Y,m]of sol){const r=div(norm(X,Y,c,m),h),f=L.slice();let good=true;for(let i=0;i<5;i++){const val=sub(add(r,rho[i]),dot(X,Y,...pins[i])),k=w[i];if(!f[k])f[k]=val;else if(!eq(val,f[k])){good=false;break;}}if(good)out.push({f,m});}return out;}
function triples(G,data){const {a,c,h}=G,{f,m}=data,K=new Set(f.map(k=>k.join())),out=[];for(let r=0;r<8;r++){const t=f[r],need=add(scale(t,1n-a),n(a*a-a)),B=add(t,n(1)),arms=[];for(let i=0;i<8;i++)if(K.has(add(scale(f[i],a),need).join()))arms.push([i,sub(B,f[i])]);for(const [i,X]of arms)for(const [j,Y]of arms)if(eq(norm(X,Y,c,m),mul(t,h,m)))out.push(64*r+8*i+j);}return out;}
function run(samples){const baseList=samples.map(x=>base(...x)),pending=[],numbers=Array(samples.length).fill(0);let seeds=0;for(let k=0;k<32768;k++){const w=S.decode(k);if(!w.includes(6)||!w.includes(7)||w.indexOf(6)>w.indexOf(7))continue;seeds++;let common=null;for(let i=0;i<baseList.length;i++){const b=baseList[i],Q=anchored(b,w);if(Q.length)numbers[i]++;const s=new Set(Q.flatMap(f=>triples(b,f)));common=common===null?s:new Set([...common].filter(v=>s.has(v)));if(common.size<12)break;}if(common.size>=12)pending.push({k,w,n:common.size});}return {samples,seeds,survivingAnchorAtVisitedSamples:numbers,pending};}
module.exports={base,anchored,triples,run};
