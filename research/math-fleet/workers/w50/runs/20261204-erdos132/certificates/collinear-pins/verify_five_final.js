function algebraicProjection(C,opposite=false){
 const trim=a=>{let k=a.length;while(k&&a[k-1]===0n)k--;return a.slice(0,k);},gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;},prim=a=>{a=trim(a);if(!a.length)return a;let g=a.reduce(gcd,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g);},rem=(a,b)=>{a=prim(a);while(a.length>=b.length){const d=a.length-b.length,z=a.at(-1),w=b.at(-1);a=prim(a.map((v,i)=>w*v-z*(b[i-d]||0n)));}return a;},pgcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){const t=rem(a,b);a=b;b=t;}return a;};
 function coeff(f){const a=Array.from({length:8},()=>[]);for(let i=0;i<8;i++)for(let j=0;j<8;j++)a[j].push(BigInt(f[opposite?8*j+i:8*i+j]));const b=a.map(trim);while(b.length&&!b.at(-1).length)b.pop();return b;}
 function det(M){const n=M.length;if(!n)return 1n;let sign=1n,prev=1n;
 for(let k=0;k<n-1;k++){let j=k;while(j<n&&!M[j][k])j++;if(j===n)return 0n;if(j!==k){[M[j],M[k]]=[M[k],M[j]];sign=-sign;}const p=M[k][k];for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){const v=M[i][j]*p-M[i][k]*M[k][j];if(v%prev)throw Error('inexact Bareiss division');M[i][j]=v/prev;}prev=p;}return sign*M[n-1][n-1];}
 const val=(a,t)=>a.reduceRight((s,x)=>s*t+x,0n);
 function res(f,g){
 if(!f.length||!g.length)return [];
 if(f.length===1&&g.length===1)return pgcd(f[0],g[0]);
 const a=f.length-1,b=g.length-1,N=a+b;
 // Bézout bounds the total-degree resultant by 9 for two cubics.
 const v=[];for(let n=0;n<=10;n++){const t=BigInt(n),F=f.map(c=>val(c,t)),G=g.map(c=>val(c,t));
 const M=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i<b?F[j-i]||0n:G[j-i+b]||0n));v.push(det(M));}
 const D=v.slice(),dif=[];for(let k=0;k<=10;k++){dif.push(D[0]);for(let i=0;i<10-k;i++)D[i]=D[i+1]-D[i];}
 if(dif[10])throw Error('unexpected degree');let p=Array(10).fill(0n),basis=[1n],fac=1n;
 for(let i=0;i<10;i++){const c=dif[i];if(c%fac)throw Error('nonintegral Newton coefficient');const u=c/fac;for(let j=0;j<basis.length;j++)p[j]+=u*basis[j];basis=Array.from({length:basis.length+1},(_,j)=>(basis[j-1]||0n)-BigInt(i)*(basis[j]||0n));fac*=BigInt(i+1);}
 return prim(p);}
 function combine(f,g,k){return Array.from({length:Math.max(f.length,g.length)},(_,j)=>trim(Array.from({length:Math.max(f[j]?.length||0,g[j]?.length||0)},(_,i)=>(f[j]?.[i]||0n)+k*(g[j]?.[i]||0n))));}
 let fallback=0,unit=0;const polys=new Map(),full=[];
 for(const item of C){const F=item.rows.map(q=>q.map(coeff));
 const rp=(u,v)=>F[u].map(x=>F[v].map(y=>res(x,y)));
 const ab=rp(0,1),bc=rp(1,2),ac=rp(0,2),group=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
 let G=pgcd(ab[i][j],ac[i][k]);if(G.length!==1)G=pgcd(G,bc[j][k]);
 if(!G.length){fallback++;for(let n=1;n<=5;n++){let H=combine(F[1][j],F[2][k],BigInt(n));while(H.length&&!H.at(-1).length)H.pop();G=res(F[0][i],H);if(G.length)break;}}
 if(!G.length)throw Error('positive dimension');if(G.length===1){unit++;continue;}
 G=prim(G);const w=G.map(String).join(',');if(!polys.has(w))polys.set(w,[]);polys.get(w).push([item.i,item.j,i,j,k]);group.push(w);}
 full.push({i:item.i,j:item.j,nonempty:group.length,distinct:new Set(group).size});}
 return {unit,fallback,polys:[...polys].map(([f,tuples])=>({f:f.split(','),tuples})),full};
}
function rationalFactors(w){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),prim=a=>{const g=a.reduce(gcd,0)*Math.sign(a.at(-1));return a.map(x=>x/g);},divs=n=>{const v=[];for(let i=1;i*i<=Math.abs(n);i++)if(n%i===0){v.push(i);if(i*i!==Math.abs(n))v.push(Math.abs(n)/i);}return v;};
 function quotient(f,d){const p=f.slice(),q=Array(f.length-d.length+1).fill(0);for(let k=q.length-1;k>=0;k--){if(p[k+d.length-1]%d.at(-1))return null;const a=p[k+d.length-1]/d.at(-1);q[k]=a;for(let j=0;j<d.length;j++)p[j+k]-=a*d[j];}return p.some(Boolean)?null:q;}
 function rec(f){f=prim(f);if(f.length<=2)return f.length===2?[f]:[];if(!f[0])return [[0,1],...rec(f.slice(1))];
 for(const d of divs(f.at(-1)))for(const c of divs(f[0]))for(const sign of [-1,1]){const l=[sign*c,d];const q=quotient(f,l);if(q)return [prim(l),...rec(q)];}
 if(f.length===5)for(const a of divs(f[4]))for(const v of divs(f[0]))for(const sign of [-1,1]){const c=sign*v,d=f[4]/a,g=f[0]/c,rad=f[3]**2+4*d*a*(a*g+c*d-f[2]);if(rad<0)continue;const r=Math.floor(Math.sqrt(rad));if(r*r!==rad)continue;
 for(const s of [-1,1]){const b=(f[3]+s*r)/(2*d);if(!Number.isInteger(b))continue;const l=[c,b,a],q=quotient(f,l);if(q)return [...rec(prim(l)),...rec(q)];}}
 if(f.length>5)throw Error('factor degree');return [f];}
 return [...new Set(rec(w.map(Number)).map(x=>x.join(',')))];
}
function checkCandidateRoots(factors){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),Q=(a,b=0,d=1)=>{if(![a,b,d].every(Number.isSafeInteger)||!d)throw Error("unsafe coordinate");const g=gcd(gcd(a,b),d)*Math.sign(d);return [a/g,b/g,d/g];},add=(a,b)=>Q(a[0]*b[2]+b[0]*a[2],a[1]*b[2]+b[1]*a[2],a[2]*b[2]),neg=a=>Q(-a[0],-a[1],a[2]),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0]+5*a[1]*b[1],a[1]*b[0]+a[0]*b[1],a[2]*b[2]),sq=a=>mul(a,a),key=a=>a.join('/');
 function roots(f){if(f.length===2)return [Q(-f[0],0,f[1])];const D=f[1]**2-4*f[0]*f[2];if(D!==5)throw Error('unrecognized coordinate field');return [-1,1].map(k=>Q(-f[1],k,2*f[2]));}
 const [Ts,Us]=factors.map(v=>v.filter(z=>z.pairs>=6).flatMap(z=>roots(z.f))),rows=[];
 for(const T of Ts)for(const U of Us){const S=[Q(0),Q(1),T,add(Q(1),T),U],L=[Q(1),T,add(Q(1),T),sub(T,Q(1)),U,sub(U,Q(1)),sub(U,T),sub(sub(U,T),Q(1))].map(sq),K=new Set(L.map(key));if(K.size!==8||K.has(key(Q(0))))continue;
 const sites=[];for(const A of L)for(const B of L){const x=mul(Q(1,0,2),add(Q(1),sub(A,B))),h=sub(A,sq(x));if(!h[0]&&!h[1])continue;
 if(S.every(p=>K.has(key(add(sq(sub(x,p)),h)))))sites.push({x,h});}
 rows.push({T,U,sites});}
 return {T:Ts.length,U:Us.length,rows};
}
const {symbolicFive}=require("./verify_five_algebraic.js"),assert=require("node:assert/strict");const C=symbolicFive(),g=[];for(const transpose of [false,true]){const r=algebraicProjection(C,transpose),groups=new Map();for(const z of r.polys)for(const f of rationalFactors(z.f)){if(!groups.has(f))groups.set(f,new Set());for(const w of z.tuples)groups.get(f).add(w.slice(0,2).join('/'));}g.push([...groups].map(([f,w])=>({f:f.split(',').map(Number),pairs:w.size})));}const result=checkCandidateRoots(g);assert.equal(result.T,15);assert.equal(result.U,11);assert.equal(result.rows.length,34);assert(result.rows.every(z=>!z.sites.length));console.log(JSON.stringify({projectionFactors:g.map(v=>v.length),survivingCoordinateValues:[result.T,result.U],nondegeneratePairs:34,offLineSites:0}));
