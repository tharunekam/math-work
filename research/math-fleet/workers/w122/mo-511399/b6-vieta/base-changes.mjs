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
const Q=[zero,one],C=[8n,105n,432n,576n].map(t=>rat(t)),D=pmul([0n,32n,420n,1728n,2304n].map(z=>rat(z)),delta),w=(D.length-1)/2,S0=[8n,106n,432n,576n].map(z=>rat(z)),L=[0n,16n,210n,864n,1152n].map(z=>rat(z));
 const nX=h-3,nY=h-w+1,N=nX+nY,s=[rat(48n)];
 for(let i=1;i<=2*h+5;i++){let d=coeff(D,2*w-i);for(let j=1;j<i;j++)d=sub(d,mul(s[j],s[i-j]));s.push(div(d,rat(96n)));}
 const pars=[...Array.from({length:nX},(_,j)=>[[...Array(j).fill(zero),...L],[]]),...Array.from({length:nY},(_,j)=>[[],[...Array(j).fill(zero),one]]),[S0.map(z=>rat(-z.a,z.b)),[]]];
 const inf=[];for(let e=h;e>=7-h;e--)inf.push(pars.map(([S,Y])=>{let v=coeff(S,e);for(let j=0;j<Y.length;j++)if(j+w>=e)v=sub(v,mul(Y[j],s[j+w-e]));return v;}));
 const locals=[rat(-1n,4n),rat(-1n,6n),rat(-1n,3n)].map(r=>{const d=sqrtRat(at(delta,r)),a=pars.map(([S,Y])=>[at(S,r),at(Y,r),at(diff(S),r),at(diff(Y),r)]);const split=[];
 if(d){const om=mul(mul(rat(2n),r),d),der=div(at(diff(D),r),mul(rat(2n),om));for(const sg of [-1,1]){const e=rat(BigInt(sg));split.push({label:sg,rows:[a.map(z=>add(z[0],mul(e,mul(om,z[1])))),a.map(z=>add(z[2],mul(e,add(mul(der,z[1]),mul(om,z[3])))))]});}}
 split.push({label:0,rows:[a.map(z=>z[0]),a.map(z=>z[1])]});return split;});
 const patterns=[];for(const a of locals[0])for(const b of locals[1])for(const c of locals[2])patterns.push({label:[a.label,b.label,c.label],rows:[...a.rows,...b.rows,...c.rows]});return {h,nX,nY,N,inf,patterns};}
const rq={minus:sub,prod:mul,quot:div,isZero:z=>!z.a};
function modContext(p){const P=BigInt(p),inv=new Uint32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
 const project=z=>{const dn=Number(z.b%P);if(!dn)throw Error('ramified certificate prime');return (Number((z.a%P+P)%P)*inv[dn])%p;};return {minus:(a,b)=>(a-b+p)%p,prod:(a,b)=>a*b%p,quot:(a,b)=>a*inv[b]%p,isZero:a=>a===0,project};}
function makeTwists(mode){
const b=[zero,one],e=[rat(-8n),one],u=pmul(b,e),v=[rat(35n,192n),rat(3n,4n),one],linear=[rat(27n,64n),one],quadratic=[rat(25n,512n),rat(5n,12n),one];
const old=[u,v,pmul(u,v)],l=mode===1?linear:quadratic;
return {twists:mode===1?[...old,pmul(l,b),pmul(l,e),pmul(pmul(l,b),v),pmul(pmul(l,e),v)]:[...old,l,pmul(l,u),pmul(l,v),pmul(pmul(l,u),v)],L:l.map(x=>mul(rat(mode===1?192n:4608n),x))};}
function baseSearch(low,high,mode,p=1009){const {twists}=makeTwists(mode),md=modContext(p);
const rows=[],candidates=[];let total=0,exclusions=0;
 for(let t=0;t<twists.length;t++)for(let h=low;h<=high;h++){const a=twistData(twists[t],h),{N,inf,patterns}=a;
 const lift=mat=>mat.map(r=>r.map(md.project)),modSolve=augmented(lift(inf),null,N,md);let exactSolve=null,exc=0;
 for(const b of patterns){total++;const m=modSolve(lift(b.rows));if(m.rank===N&&m.contradiction){exc++;exclusions++;continue;}
  if(!exactSolve)exactSolve=augmented(inf,null,N,rq);const r=exactSolve(b.rows);if(r.contradiction){exc++;exclusions++;continue;}if(r.rank<N)throw Error('non-isolated polynomial family '+[t,h,b.label]);const x=r.solution.slice(0,a.nX),y=r.solution.slice(a.nX);if(!x.at(-1).a)continue;
  const F=pmul(psum(pmul([zero,one],x),[one]),psum(pmul([8n,105n,432n,576n].map(z=>rat(z)),x),[one])),check=pmul(twists[t],pmul(y,y));if(F.some((z,i)=>sub(z,coeff(check,i)).a))throw Error('norm failed');candidates.push({twist:t,degree:h-4,pattern:b.label,x:x.map(fmt),y:y.map(fmt)});}
 rows.push({twist:t,degree:h-4,systems:patterns.length,excluded:exc});}
 return {low,high,p,total,exclusions,rows,candidates};}
function checkBase(row,mode){const {twists,L}=makeTwists(mode),delta=row.twist<0?[one]:twists[row.twist],X=row.x.map(q=>{const v=q.split('/').map(BigInt);return rat(v[0],v[1]??1n)}),P=pmul(pmul(psum(pmul([rat(8n)],X),[one]),L),delta);while(P.length&&!P.at(-1).a)P.pop();if(!P.length)return true;if(!(P.length%2))return false;const n=(P.length-1)/2,v=Array(n+1).fill(zero);v[n]=sqrtRat(P.at(-1));if(!v[n])return false;for(let j=n-1;j>=0;j--){let z=P[n+j];for(let i=j+1;i<n;i++)z=sub(z,mul(v[i],v[n+j-i]));v[j]=div(z,mul(rat(2n),v[n]));}return pmul(v,v).every((t,i)=>!sub(t,P[i]).a);}
export {baseSearch,checkBase};
if(process.argv[1] && import.meta.url===(await import('node:url')).pathToFileURL(process.argv[1]).href){const t=Number(process.argv[2]);const r=baseSearch(4,t===1?48:52,t);console.log(JSON.stringify({...r,candidates:r.candidates.map(z=>({...z,remainingSquare:checkBase(z,t)}))}));}
