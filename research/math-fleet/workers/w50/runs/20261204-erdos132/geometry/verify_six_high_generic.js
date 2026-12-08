function highCircleGeneric(chart,seed=0){
 const p=65521,mod=x=>(x%p+p)%p,modexp=n=>(n%(p-1)+p-1)%(p-1),pow=(a,n)=>{a=mod(a);n=modexp(n);let x=1;for(;n;n=Math.floor(n/2),a=mod(a*a))if(n%2)x=mod(x*a);return x;},inv=a=>{if(!a)throw Error('singular denominator');return pow(a,-1)};
 const rays=chart.rays.map(r=>r.map((_,j)=>r.slice(0,j+1).reduce((a,b)=>a+b,0)));
 const sum=rays.map(r=>chart.word.reduce((s,i)=>s+r[i],0)),n=Math.min(...sum),pivot=sum.indexOf(n),indices=sum.map((_,i)=>i).filter(i=>i!==pivot);
 if((p-1)%n)throw Error('torsion order');
 let eta=1;for(let a=2;n>1;a++){eta=pow(a,(p-1)/n);if(pow(eta,n)===1&&Array.from({length:n-1},(_,i)=>pow(eta,i+1)).every(v=>v!==1))break;}
 const tors=x=>(x%n+n)%n,zero=Array(indices.length+1).fill(0),add=(a,b)=>a.map((x,i)=>i?x+b[i]:tors(x+b[i])),neg=a=>a.map((x,i)=>i?-x:tors(-x)),sub=(a,b)=>add(a,neg(b)),key=v=>v.join(','),canon=v=>key(v)<key(neg(v))?key(v):key(neg(v));
 const V=[zero];for(const k of chart.word){const a=rays[pivot][k];V.push(add(V.at(-1),[a,...indices.map(j=>n*rays[j][k]-sum[j]*a)]));}
 if(key(V.pop())!==key(zero))throw Error('host word');
 const slopes=V.map(v=>v.slice(1));if(!slopes.some(a=>slopes.some(b=>a.some((_,i)=>a.some((_,j)=>a[i]*b[j]!==a[j]*b[i])))))throw Error('rank below two');
 if(indices.length===3)for(const a of slopes)for(const b of slopes)for(const c of slopes)if(a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))throw Error('rank above two');
 const D=new Map();for(let i=0;i<6;i++)for(let j=0;j<i;j++){const v=sub(V[i],V[j]);D.set(canon(v),v);}if(D.size!==chart.classes)throw Error('chord rank mismatch');
 const coeff=indices.map((_,i)=>[29,173,2173,3167][i]+(seed+1)*[67,239,389,43][i]),val=v=>v.slice(1).reduce((z,j,i)=>mod(z*pow(coeff[i],j)),pow(eta,v[0])),X=V.map(val),Y=X.map(inv),L=[...D.values()],ds=z=>mod(2-z-inv(z)),q=L.map(v=>ds(val(v)));
 if(new Set(X).size!==6||new Set(q).size!==q.length||q.includes(0))return null;
 const Q=new Set(q),all=[0,1,2,3,4,5],selections=[[]];if(q.length===7)for(let j=0;j<6;j++){selections.push([j]);for(let i=0;i<j;i++)selections.push([i,j]);}const tentative=[];
 for(const J of selections){const anchors=all.filter(i=>!J.includes(i)),[a,b,c]=anchors,xx=mod(Y[b]-Y[a]),xy=mod(X[b]-X[a]),yx=mod(Y[c]-Y[a]),yy=mod(X[c]-X[a]),det=inv(mod(xx*yy-xy*yx));
 for(let l=0;l<q.length;l++)for(let m=0;m<q.length;m++)for(let o=0;o<q.length;o++){
 const dx=mod(q[l]-q[m]),dy=mod(q[l]-q[o]),x=mod(det*mod(dx*yy-dy*xy)),y=mod(det*mod(xx*dy-yx*dx)),vals=all.map(i=>mod(1+mod(x*y)-mod(x*Y[i])-mod(y*X[i])));
 if(vals[a]!==q[l]||anchors.some(i=>!Q.has(vals[i]))||J.length===2&&vals[J[0]]!==vals[J[1]])continue;
 if(l===m&&m===o)continue;
 const onUnit=[L[l],neg(L[l])].some(v=>{const site=add(V[a],v);return canon(sub(site,V[b]))===canon(L[m])&&canon(sub(site,V[c]))===canon(L[o]);});
 if(!onUnit)tentative.push({J,abc:[l,m,o]});}}
 return {seed,torsion:n,q:q.length,raw:tentative.length};
}

const assert=require('node:assert/strict');
const charts=require('./six-circular-angular-sections.json').higherSections;
for(let d=2;d*d<=65521;d++)assert(65521%d!==0);
const rows=charts.map((chart,i)=>{let best=null;for(let seed=0;seed<3;seed++){const row=highCircleGeneric(chart,seed);if(row&&(!best||row.raw<best.raw))best=row;if(best&&best.raw===0)break;}assert(best&&best.raw===0);return {i,q:chart.classes,seed:best.seed,extra:best.raw};});
assert.equal(rows.length,174);console.log(JSON.stringify(rows));
