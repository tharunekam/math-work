function arithmetic(rad=0n){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
 function q(a,b=0n,d=1n){a=BigInt(a);b=BigInt(b);d=BigInt(d);if(d===0n)throw Error('zero denominator');if(!rad)b=0n;const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]}
 const n=x=>Array.isArray(x)?x:q(x);
 const add=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*f+c*d,b*f+c*e,c*f)};
 const neg=x=>{const[a,b,c]=n(x);return q(-a,-b,c)};
 const sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*d+rad*b*e,a*e+b*d,c*f)};
 const div=(x,y)=>{const [a,b,c]=n(y);return mul(x,q(c*a,-c*b,a*a-rad*b*b))};
 const eq=(x,y)=>{const [a,b]=sub(x,y);return a===0n&&b===0n};
 const sign=x=>{const [a,b]=n(x);if(!b)return Math.sign(Number(a));if(!a)return Math.sign(Number(b));if((a>0n)===(b>0n))return a>0n?1:-1;return (a>0n?1:-1)*Math.sign(Number(a*a-rad*b*b))};
 const show=x=>{const [a,b,c]=n(x);return b?'('+a.toString()+'+'+b.toString()+'sqrt('+rad.toString()+'))/'+c.toString():c===1n?a.toString():a.toString()+'/'+c.toString()};
 return {q,add,sub,mul,div,eq,sign,show,rad};
}
function quadRoots(A,B,C){const rr=arithmetic();
 if(!A[0])return B[0]?[[rr,rr.div(rr.sub(0,C),B)]]:[];
 const a=A[0]*B[2]*C[2],b=A[2]*B[0]*C[2],c=A[2]*B[2]*C[0],v=b*b-4n*a*c;if(v<0n)return [];
 let t=v;if(v){for(;;){const u=(t+v/t)/2n;if(u>=t)break;t=u}}
 if(t*t===v)return [1n,-1n].map(s=>[rr,rr.q(-b+s*t,0n,2n*a)]);
 const f=arithmetic(v);return [1n,-1n].map(s=>[f,f.q(-b,s,2n*a)]);
}
function certifyDiamond(){
 const Q=arithmetic(),P=[];for(let i=0;i<3;i++)for(let j=i;j<3;j++)for(let k=0;k<3;k++)for(let l=k;l<3;l++){
  const coeff=t=>+(i===t)+(j===t)-(k===t)-(l===t),a=coeff(1),b=coeff(2);if(!a&&!b)continue;
  P.push({a,b,w:(i===j?1:2)*(k===l?1:2),key:[i,j,k,l].join(''),value(f,B,C){const v=[f.q(0),B,C],u=f.div(f.sub(v[j],v[i]),2),z=f.div(f.sub(v[l],v[k]),2);return f.sub(f.add(f.add(f.div(f.mul(u,u),3),f.mul(z,z)),f.div(3,4)),f.div(f.add(v[i],v[j]),2))}})
 }
 const result=new Map();let zeroFamilies=0;
 function test(f,B,C,p){if(f.sign(B)<=0||f.sign(f.sub(C,B))<=0)return;const lo=p.value(f,B,C),r=[lo,f.add(lo,B),f.add(lo,C)];
 if(f.sign(lo)<=0||f.sign(f.sub(3,r[2]))<=0||r.some(x=>f.eq(x,1)))return;
 const reports=P.filter(h=>f.eq(f.add(f.mul(h.a,B),f.mul(h.b,C)),1)&&f.eq(h.value(f,B,C),lo)),count=reports.reduce((n,h)=>n+h.w,0);if(count>=6){const radii=r.map(f.show);result.set(radii.join(','),{radii,count,profiles:reports.map(h=>h.key)})}}
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){const p=P[i],q=P[j],det=p.a*q.b-p.b*q.a;
 if(det){test(Q,Q.div(q.b-p.b,det),Q.div(p.a-q.a,det),p);continue}
 if(p.a!==q.a||p.b!==q.b)continue;
 const coords=(f,t)=>[f.add(p.a?f.div(1,p.a):0,f.mul(p.b,t)),f.sub(p.a?0:f.div(1,p.b),f.mul(p.a,t))];
 const g=t=>{const [B,C]=coords(Q,t);return Q.sub(p.value(Q,B,C),q.value(Q,B,C))},c=g(0),g1=g(1),g2=g(-1),a=Q.sub(Q.div(Q.add(g1,g2),2),c),b=Q.div(Q.sub(g1,g2),2);
 if(Q.eq(a,0)&&Q.eq(b,0)&&Q.eq(c,0))zeroFamilies++;
 for(const [f,t] of quadRoots(a,b,c))test(f,...coords(f,t),p);
 }
 if(zeroFamilies)throw Error('unchecked pencil of observers');
 return {profileTypes:P.length,identical_pencils:zeroFamilies,rich:[...result.values()]};
}
function certifyTriangle(r,s,t){
 const F=arithmetic(),g=r+s-t,den=4*r*s-g*g,T=[];for(let i=0;i<8;i++){
 const m=[i&1,(i>>1)&1,(i>>2)&1];
 function value(h){const a=F.add(r,F.mul(h,m[0]-m[1])),b=F.add(s,F.mul(h,m[0]-m[2]));
  const x=F.div(F.sub(F.mul(2*s,a),F.mul(g,b)),den),y=F.div(F.sub(F.mul(2*r,b),F.mul(g,a)),den);
  return F.sub(F.add(F.add(F.mul(r,F.mul(x,x)),F.mul(g,F.mul(x,y))),F.mul(s,F.mul(y,y))),F.mul(h,m[0]))}
 const c=value(0),p=value(1),q=value(-1);T.push({i,value,lin:F.div(F.sub(p,q),2),quad:F.sub(F.div(F.add(p,q),2),c)})
 }
 const identical={},rich=new Map();
 for(const p of T){const key=[p.lin,p.quad].map(F.show).join(',');identical[key]=(identical[key]||0)+1;
 for(const q of T){if(F.eq(p.quad,q.quad))continue;const h=F.div(F.sub(q.lin,p.lin),F.sub(p.quad,q.quad));if(F.sign(h)<=0)continue;
 const lo=p.value(h),hi=F.add(lo,h);if(F.sign(lo)<=0||F.sign(F.sub(3,hi))<=0||F.eq(lo,1)||F.eq(hi,1))continue;
 const rows=T.filter(z=>F.eq(z.value(h),lo));if(rows.length>=4){const radii=[lo,hi].map(F.show);rich.set(radii.join(','),{radii,types:rows.map(z=>z.i)})}}}
 if(Math.max(...Object.values(identical))>=4)throw Error('unchecked moving triangle family');
 return {squaredSides:[r,s,t],unrestrictedFamilyMax:Math.max(...Object.values(identical)),rich:[...rich.values()]};
}
function parents(palette){const counts=new Map;let samples=0;for(const m of palette){const s=[[0,0],[2*m,0]],D=palette.filter(x=>x<=m);for(const x of D)for(const y of D){const u=x-y+m,r=4*m*x-u*u;if(r>=0){s.push([u,r]);if(r)s.push([u,-r])}}const tbl=s.map(([u,r])=>s.map(([v,t])=>{const rr=Math.abs(r*t),z=Math.round(Math.sqrt(rr));if(rr!==z*z)return -1;const val=(u-v)**2+Math.abs(r)+Math.abs(t)-2*Math.sign(r*t)*z;return val%(4*m)?-1:val/(4*m)}));const inter=d=>d!==3&&d!==9;function go(P,V,F,e){samples++;counts.set([P.length,...e].join(','),[P.length,...e]);for(let k=0;k<V.length;k++){const j=V[k],L=P.map(i=>tbl[i][j]),C=F.filter((_,i)=>!inter(L[i]));let g=C.length?C[0]:Math.max(...F)+1;if(g>=3||F.filter(i=>i===g).length>=4||L.some((v,i)=>inter(v)===(F[i]===g)))continue;const ee=[...e];for(const v of L)ee[palette.indexOf(v)]++;go([...P,j],V.slice(k+1).filter(t=>D.includes(tbl[t][j])),[...F,g],ee)}}go([0,1],s.map((_,i)=>i).slice(2),[0,+inter(m)],palette.map(x=>+(x===m)))}return {samples,counts:[...counts.values()]}}
function verify(){
 const diamond=certifyDiamond(),triangles=[[1,1,1],[1,1,3],[3,3,1]].map(x=>certifyTriangle(...x));
 if(diamond.rich.length!==1||diamond.rich[0].radii.join(',')!=='1/3,4/3,7/3')throw Error('diamond palette');
 if(triangles.flatMap(v=>v.rich.map(x=>x.radii.join(','))).sort().join(';')!=='1/3,4/3;1/3,7/3')throw Error('triangle palettes');
 const parentsByPalette=[[1,3,4,9],[1,3,7,9],[1,3,4,7,9]].map(palette=>{
   const q=parents(palette),maxBySize={};for(const row of q.counts){const s=row[0],e=row[3];if(e>s)throw Error('frequent color survived');maxBySize[s]=Math.max(maxBySize[s]||0,e)}
   return {scaled_squared_palette:palette,underfull_squared_color:palette[2],anchored_configs:q.samples,distinct_count_vectors:q.counts.length,maxBySize}
 });
 return {diamond,triangles,parentsByPalette};
}

console.log(JSON.stringify(verify(),null,2));
