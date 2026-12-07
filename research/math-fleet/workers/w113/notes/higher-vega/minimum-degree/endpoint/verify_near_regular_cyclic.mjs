// Check the projective cut and the exact surplus potential on literal nonregular hosts.
import assert from 'node:assert/strict';
const sum=a=>a.reduce((s,v)=>s+v,0), eq=(a,b)=>assert.equal(a,b);
const adj=(k,a,b)=>{const delta=Math.abs(a-b);const d=Math.min(delta,6*k-delta);return d>=k&&d<2*k;};
let seed=52113, graphs=0, cuts=0, identities=0, tinySurplus=0, nearRegular=0, noBalancedCut=0;
function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);}
function singleton(j,w){const c=[0,0,0,0,0,0];c[j+3*random(2)]=w;return c;}
function full(m){return Array.from({length:6},(_,i)=>m[i%3]/2);}
function make(large) {
  const t=2,d=[t,t,-2*t], cols=[];
  function pair() {
    const b=(large?30000:20)+2*random(20);
    const m=[b,b-2*d[0],b-2*d[0]-2*d[1]];
    const B=Math.max(...m)+4+2*random(17);
    cols.push(full(m),full(m.map(x=>B-x)));
  }
  const len=2+3*random(4);
  for(let i=0;i<len;i++){
    const j=i%3;
    if(i===0||random(3)) pair();
    cols.push(singleton(j,3*t));d[j]-=3*t;d[(j+2)%3]+=3*t;
  }
  return cols;
}
function translated(cols,r) {
  const k=cols.length,out=Array.from({length:k},()=>Array(6).fill(0));
  for(let h=0;h<k;h++) for(let a=0;a<6;a++){
    const y=(a*k+h-r+6*k)%(6*k);out[y%k][Math.floor(y/k)]+=cols[h][a];
  }
  return out;
}
function test(cols) {
  const k=cols.length,N=sum(cols.map(sum)), sites=[];
  for(let r=0;r<k;r++)for(let a=0;a<6;a++)if(cols[r][a])sites.push({x:a*k+r,r,j:a%3,w:cols[r][a]});
  const V=[0,0,0],D=[0,0,0];let W=0;
  for(const v of sites){
    const nbr=sites.filter(z=>adj(k,v.x,z.x));
    v.s=sum(nbr.map(z=>z.w))-N/3;assert(v.s>=0);v.g=sum(nbr.filter(z=>z.j===(v.j+2)%3).map(z=>z.w));
    W+=v.w*v.s;V[v.j]+=v.w;
  }
  assert(W>0);
  const raw=[0,V[0]-N/3, V[0]+V[1]-2*N/3];
  const b=raw.map(x=>x-(Math.max(...raw)+Math.min(...raw))/2),L=[0,0,0],E=[0,0,0];
  const P=(x,j)=>-(x[j]-x[(j+1)%3])*(x[j]-x[(j+2)%3])/2;
  const d0=V.map(x=>x-N/3);
  let r2=Infinity;
  for(let r=0;r<k;r++){
    const col=sites.filter(z=>z.r===r),f=col.length===6,m=[0,0,0];for(const z of col)m[z.j]+=z.w;
    const X=L.map((x,i)=>x+b[i]),d=X.map((x,i)=>X[(i+1)%3]-x);
    const norm=v=>sum(v.map(z=>z*z));
    r2=Math.min(r2,norm(d));cuts++;
    if(!f){
      eq(col.length,1);const j=col[0].j,delta=Math.max(0,Math.min(m[j],(d[j]-d[(j+2)%3])/2));
      const at=d.slice();at[j]-=delta;at[(j+2)%3]+=delta;r2=Math.min(r2,norm(at));
    }
    for(let j=0;j<3;j++){
      const value=(X[j]**2-b[j]**2)/2+P(X,j)-P(b,j)+(D[j]-D[(j+1)%3]+D[(j+2)%3])/2-b[(j+2)%3]*L[j];
      eq(E[j],value);identities++;
      if(f){
        const g=col.find(z=>z.j===j).g;
        for(const y of [m[j]/4,m[j]/2,3*m[j]/4]) {
          const Z=X[j]+y;
          const expected=(Z**2-b[j]**2)/2+P(X,j)-P(b,j)+(D[j]-D[(j+1)%3]+D[(j+2)%3])/2-b[(j+2)%3]*(L[j]+y)+y*(m[j]-y)/2;
          eq(E[j]+g*y,expected);identities++;
        }
      }
    }
    for(const z of col){L[z.j]+=z.w;E[z.j]+=z.w*z.g;D[z.j]+=z.w*z.s;}
  }
  eq(sum(D),W);assert(4*r2<=9*W);if(r2>0)noBalancedCut++;
  if(10**7*W<=N*N)tinySurplus++;
  if(20000*W<=N*N)nearRegular++;
  graphs++;
}
for(let i=0;i<200;i++){const c=make(i%2===0);test(translated(c,random(c.length)));}
assert(tinySurplus>0 && noBalancedCut>0);
assert(569/28800+3/(5*3150)+9/(4*10**7)<399/20000);
function rat(a,b){return [BigInt(a),BigInt(b)];}
function add([a,b],[c,d]){return [a*d+b*c,b*d];}
function less([a,b],[c,d]){return a*d<b*c;}
const start=add(rat(1,72),rat(13,160000)), cap=rat(399,20000);
for(const extra of [rat(529,180000),rat(1,288),add(rat(299,67500),rat(363,252000)),rat(3,2240)])
  assert(less(add(start,extra),cap));
let crossingChecks=0;
for(let u=1;u<=75;u++)for(let v=1;v<=75;v++)for(let w=1;w<=v;w++) {
  if(u+v+w>75||Math.max(u,v)-Math.min(u,w)>23)continue;
  const e=u-v;
  if(e>0)assert(3*(v+w)<=2*(75-e));
  assert(150*150*299*8>=67500*e*(v+w));
  crossingChecks++;
}
console.log(JSON.stringify({graphs,cuts,identities,tinySurplus,nearRegular,noBalancedCut,crossingChecks}));
