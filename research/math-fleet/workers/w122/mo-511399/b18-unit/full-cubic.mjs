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
function rref(matrix,N,ctx){const {minus,prod,quot,isZero}=ctx,M=matrix.map(r=>[...r]),pivs=[];let i=0;for(let j=0;j<N;j++){let k=i;while(k<M.length&&isZero(M[k][j]))k++;if(k===M.length)continue;[M[k],M[i]]=[M[i],M[k]];const v=M[i][j];for(let l=j;l<=N;l++)M[i][l]=quot(M[i][l],v);for(let h=0;h<M.length;h++){if(h===i||isZero(M[h][j]))continue;const f=M[h][j];for(let l=j;l<=N;l++)M[h][l]=minus(M[h][l],prod(f,M[i][l]));}pivs.push(j);i++;}
return {M,pivs,contradiction:M.some(r=>r.slice(0,N).every(isZero)&&!isZero(r[N]))};}
function augmented(inf,locals,N,ctx){const common=rref(inf,N,ctx),f=Array.from({length:N},(_,i)=>i).filter(i=>!common.pivs.includes(i));
 return local=>{const aux=local.map(row=>{const v=[...row];for(let i=0;i<common.pivs.length;i++){const p=common.pivs[i],c=v[p];if(ctx.isZero(c))continue;for(let j=p;j<=N;j++)v[j]=ctx.minus(v[j],ctx.prod(c,common.M[i][j]));}return [...f.map(j=>v[j]),v[N]];});
 const extra=rref(aux,f.length,ctx);const rank=common.pivs.length+extra.pivs.length,contradiction=common.contradiction||extra.contradiction;if(contradiction||rank!==N)return {rank,contradiction};const solution=Array(N);extra.pivs.forEach((j,i)=>solution[f[j]]=extra.M[i][f.length]);common.pivs.forEach((j,i)=>{let v=common.M[i][N];for(let k of f)v=ctx.minus(v,ctx.prod(common.M[i][k],solution[k]));solution[j]=v;});return {rank,contradiction,solution};};}
function twistData(delta,h){
const Q=[zero,one],C=[8n,969n,38880n,518400n].map(t=>rat(t)),D=pmul([0n,32n,3876n,155520n,2073600n].map(z=>rat(z)),delta),w=(D.length-1)/2,S0=[8n,970n,38880n,518400n].map(z=>rat(z)),L=[0n,16n,1938n,77760n,1036800n].map(z=>rat(z));
 const nX=h-3,nY=h-w+1,N=nX+nY,s=[rat(1440n)];
 for(let i=1;i<=2*h+5;i++){let d=coeff(D,2*w-i);for(let j=1;j<i;j++)d=sub(d,mul(s[j],s[i-j]));s.push(div(d,rat(2880n)));}
 const pars=[...Array.from({length:nX},(_,j)=>[[...Array(j).fill(zero),...L],[]]),...Array.from({length:nY},(_,j)=>[[],[...Array(j).fill(zero),one]]),[S0.map(z=>rat(-z.a,z.b)),[]]];
 const inf=[];for(let e=h;e>=7-h;e--)inf.push(pars.map(([S,Y])=>{let v=coeff(S,e);for(let j=0;j<Y.length;j++)if(j+w>=e)v=sub(v,mul(Y[j],s[j+w-e]));return v;}));
 const locals=[rat(-1n,40n),rat(-1n,45n),rat(-1n,36n)].map(r=>{const d=sqrtRat(at(delta,r)),a=pars.map(([S,Y])=>[at(S,r),at(Y,r),at(diff(S),r),at(diff(Y),r)]);const split=[];
 if(d){const om=mul(mul(rat(2n),r),d),der=div(at(diff(D),r),mul(rat(2n),om));for(const sg of [-1,1]){const e=rat(BigInt(sg));split.push({label:sg,rows:[a.map(z=>add(z[0],mul(e,mul(om,z[1])))),a.map(z=>add(z[2],mul(e,add(mul(der,z[1]),mul(om,z[3])))))]});}}
 split.push({label:0,rows:[a.map(z=>z[0]),a.map(z=>z[1])]});return split;});
 const patterns=[];for(const a of locals[0])for(const b of locals[1])for(const c of locals[2])patterns.push({label:[a.label,b.label,c.label],rows:[...a.rows,...b.rows,...c.rows]});return {h,nX,nY,N,inf,patterns};}
const rq={minus:sub,prod:mul,quot:div,isZero:z=>!z.a};
function modContext(p){const P=BigInt(p),inv=new Uint32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
 const project=z=>{const dn=Number(z.b%P);if(!dn)throw Error('ramified certificate prime');return (Number((z.a%P+P)%P)*inv[dn])%p;};return {minus:(a,b)=>(a-b+p)%p,prod:(a,b)=>a*b%p,quot:(a,b)=>a*inv[b]%p,isZero:a=>a===0,project};}
function searchTwists(low,high,p=1009){
 const u=[zero,rat(-8n),one],v=[rat(323n,172800n),rat(3n,40n),one],twists=[u,v,pmul(u,v)],md=modContext(p);
 const rows=[],candidates=[];let total=0,exclusions=0;
 for(let t=0;t<twists.length;t++)for(let h=low;h<=high;h++){const a=twistData(twists[t],h),{N,inf,patterns}=a;
 const lift=mat=>mat.map(r=>r.map(md.project)),modSolve=augmented(lift(inf),null,N,md);let exactSolve=null,exc=0;
 for(const b of patterns){total++;const m=modSolve(lift(b.rows));if(m.rank===N&&m.contradiction){exc++;exclusions++;continue;}
  if(!exactSolve)exactSolve=augmented(inf,null,N,rq);const r=exactSolve(b.rows);if(r.contradiction){exc++;exclusions++;continue;}if(r.rank<N)throw Error('non-isolated polynomial family '+[t,h,b.label]);const x=r.solution.slice(0,a.nX),y=r.solution.slice(a.nX);if(!x.at(-1).a)continue;
  const F=pmul(psum(pmul([zero,one],x),[one]),psum(pmul([8n,969n,38880n,518400n].map(z=>rat(z)),x),[one])),check=pmul(twists[t],pmul(y,y));if(F.some((z,i)=>sub(z,coeff(check,i)).a))throw Error('norm failed');candidates.push({twist:t,degree:h-4,pattern:b.label,x:x.map(fmt),y:y.map(fmt)});}
 rows.push({twist:t,degree:h-4,systems:patterns.length,excluded:exc});}
 return {low,high,p,total,exclusions,rows,candidates};}
function test(row){const P=row.x.map(z=>{const q=z.split('/');return rat(BigInt(q[0]),BigInt(q[1]??1));}),ds=[[zero,rat(-8n),one],[rat(323n,172800n),rat(3n,40n),one]];ds.push(pmul(...ds));let H=psum(pmul([rat(8n)],P),[one]),D=ds[row.twist],quot=Array(Math.max(0,H.length-D.length+1)).fill(zero);
while(H.length>=D.length){const k=H.length-D.length,t=div(H.at(-1),D.at(-1));quot[k]=t;for(let j=0;j<D.length;j++)H[j+k]=sub(H[j+k],mul(t,D[j]));while(H.length&&!H.at(-1).a)H.pop();}
if(H.some(t=>t.a))return {ok:false,reason:'division'};if(!quot.length)return {ok:true,root:['0']};if(!(quot.length%2))return {ok:false,reason:'parity'};const n=(quot.length-1)/2,q=Array(n+1).fill(zero);q[n]=sqrtRat(quot.at(-1));if(!q[n])return {ok:false,reason:'leading'};for(let i=n-1;i>=0;i--){let t=quot[n+i];for(let j=i+1;j<n;j++)t=sub(t,mul(q[j],q[n+i-j]));q[i]=div(t,mul(rat(2n),q[n]));}const sq=pmul(q,q);if(sq.some((v,i)=>sub(v,quot[i]).a))return {ok:false,reason:'square'};return {ok:true,root:q.map(fmt)};}

const primary=searchTwists(4,44,1009),secondary=searchTwists(4,44,1013);for(const r of [primary,secondary])r.candidates=r.candidates.map(z=>({...z,firstFactor:test(z)}));if(primary.total!==1845||primary.exclusions!==1837||JSON.stringify(primary.candidates)!==JSON.stringify(secondary.candidates))throw Error('independent certificate mismatch');console.log(JSON.stringify({primary,secondary:{p:secondary.p,systems:secondary.total,excluded:secondary.exclusions,candidates:secondary.candidates.length,matched:true}},null,2));
