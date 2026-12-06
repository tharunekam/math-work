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
const rq={minus:sub,prod:mul,quot:div,isZero:z=>!z.a};
function modContext(p){const P=BigInt(p),inv=new Uint32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
 const project=z=>{const dn=Number(z.b%P);if(!dn)throw Error('ramified certificate prime');return (Number((z.a%P+P)%P)*inv[dn])%p;};return {minus:(a,b)=>(a-b+p)%p,prod:(a,b)=>a*b%p,quot:(a,b)=>a*inv[b]%p,isZero:a=>a===0,project};}
function seriesRoot(P,n){const w=(P.length-1)/2;if(w%1)throw Error('nonintegral infinity exponent');const s=[sqrtRat(P.at(-1))];if(!s[0])throw Error('leading coefficient not square');for(let i=1;i<=n;i++){let z=coeff(P,2*w-i);for(let j=1;j<i;j++)z=sub(z,mul(s[j],s[i-j]));s.push(div(z,mul(rat(2n),s[0])));}return {w,s};}
function torusSetup(mask,top){
const B=[zero,one],C=[8n,105n,432n,576n].map(v=>rat(v)),u=[zero,rat(-8n),one],v=[rat(35n,192n),rat(3n,4n),one],base=[ [one],u,v,pmul(u,v)][mask%4],kappa=mask>=4?2:1,delta=base.map(t=>mul(t,rat(BigInt(kappa)))),pair=[0n,16n,210n,864n,1152n].map(v=>rat(v)),S0=[8n,106n,432n,576n].map(v=>rat(v)),L=[225n,1920n,4608n].map(v=>rat(v)),D0=pmul(pair.map(v=>mul(v,rat(2n))),base),Delta=D0.map(x=>mul(x,rat(BigInt(kappa)))),n=2*top+8;
const T=seriesRoot(D0,n),J=seriesRoot(L.map(x=>div(x,rat(2n))),n);let inf1=T,inf2=T;
if(kappa===2){const a=[],b=[];for(let i=0;i<=n;i++){let s=zero,v=T.s[i];for(let j=0;j<=i;j++)s=add(s,mul(T.s[j],J.s[i-j]));for(let j=1;j<=i;j++)v=sub(v,mul(J.s[j],b[i-j]));a.push(mul(rat(2n),s));b.push(div(v,J.s[0]));}inf1={w:T.w+1,s:a};inf2={w:T.w-1,s:b};}
const local=[rat(-1n,4n),rat(-1n,6n),rat(-1n,3n)].map(r=>{
const lr=at(L,r),dr=at(Delta,r),plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],times=(a,b)=>[add(mul(a[0],b[0]),mul(lr,mul(a[1],b[1]))),add(mul(a[0],b[1]),mul(a[1],b[0]))],neg=a=>a.map(x=>sub(zero,x)),inv=a=>{const h=sub(mul(a[0],a[0]),mul(lr,mul(a[1],a[1])));return [div(a[0],h),div(sub(zero,a[1]),h)];};
if(sqrtRat(lr))throw Error('expected inert base root');const u=sqrtRat(dr),v=sqrtRat(div(dr,lr)),om=u?[u,zero]:v?[zero,v]:null,dOm=om?times([at(diff(Delta),r),zero],inv(times([rat(2n),zero],om))):null,ds=[zero,div(at(diff(L),r),mul(rat(2n),lr))],p=at(pair,r),dp=at(diff(pair),r);
const P=[one];for(let i=1;i<=top+4;i++)P.push(mul(P[i-1],r));const bank=[[],[],[],[]],z0=[zero,zero];
for(let i=0;i<=top;i++){const z=P[i],dz=i?mul(rat(BigInt(i)),P[i-1]):zero,s=mul(p,z),dS=add(mul(dp,z),mul(p,dz));bank[0].push([[s,zero],z0,[dS,zero],z0]);bank[1].push([[zero,s],z0,[zero,add(dS,mul(s,ds[1]))],z0]);bank[2].push([z0,[z,zero],z0,[dz,zero]]);bank[3].push([z0,[zero,z],z0,[zero,add(dz,mul(z,ds[1]))]]);}
return {bank,last:[[sub(zero,at(S0,r)),zero],z0,[sub(zero,at(diff(S0),r)),zero],z0],plus,times,neg,om,dOm};});
return {B,C,delta,kappa,w:T.w,pair,S0,L,inf1,inf2,local};}
function torusData(c,h){const {kappa,w,pair,S0,inf1,inf2}=c;const n=[h-3,h-4,h-w+1,h-w],order=kappa===1?[0,2,1,3]:[0,3,1,2];const make=(branch,sq)=>{const U=order[2*branch],V=order[2*branch+1],inf=[];for(let e=h-branch;e>=7-h-branch;e--)inf.push([...Array.from({length:n[U]},(_,j)=>coeff(pair,e-j)),...Array.from({length:n[V]},(_,j)=>sub(zero,j+sq.w>=e?sq.s[j+sq.w-e]:zero)),branch?zero:sub(zero,coeff(S0,e))]);return {N:n[U]+n[V],inf};};const blocks=[make(0,inf1),make(1,inf2)];
const local=c.local.map(l=>{const cols=[...order.flatMap(j=>l.bank[j].slice(0,n[j])),l.last],cases=[];for(let sign of l.om?[-1,0,1]:[0]){const q=cols.map(z=>{if(!sign)return[z[0],z[1]];const om=sign===1?l.om:l.neg(l.om),dom=sign===1?l.dOm:l.neg(l.dOm);return [l.plus(z[0],l.times(om,z[1])),l.plus(z[2],l.plus(l.times(om,z[3]),l.times(dom,z[1])))];});const rows=[];for(let j of [0,1])for(let k of [0,1])rows.push(q.map(z=>z[j][k]));cases.push({sign,rows});}return cases;});
const pats=[];for(let p of local[0])for(let q of local[1])for(let r of local[2])pats.push({sign:[p.sign,q.sign,r.sign],rows:[...p.rows,...q.rows,...r.rows]});return {blocks,n,order,pats};}
function pairReducer(blocks,ctx){const {minus,prod,isZero}=ctx;const c=blocks.map(o=>{const rr=rref(o.inf,o.N,ctx);return {...rr,N:o.N,free:Array.from({length:o.N},(_,j)=>j).filter(j=>!rr.pivs.includes(j))};}),N=c[0].N+c[1].N,F=c[0].free.length+c[1].free.length;
return local=>{const reduced=local.map(row=>{let rhs=row[N],offset=0;const free=[];for(const b of c){let w=row.slice(offset,offset+b.N);for(let i=0;i<b.pivs.length;i++){const p=b.pivs[i],f=w[p];if(isZero(f))continue;rhs=minus(rhs,prod(f,b.M[i][b.N]));for(let j=p;j<b.N;j++)w[j]=minus(w[j],prod(f,b.M[i][j]));}free.push(...b.free.map(j=>w[j]));offset+=b.N;}return [...free,rhs];});
const rr=rref(reduced,F,ctx);const rank=c[0].pivs.length+c[1].pivs.length+rr.pivs.length,contradiction=rr.contradiction||c.some(b=>b.contradiction);if(contradiction||rank!==N)return {rank,N,contradiction};
const flat=[];let off=0;for(const b of c){const s=Array(b.N);for(let j=0;j<b.free.length;j++)s[b.free[j]]=rr.M[off+j][F];for(let i=0;i<b.pivs.length;i++){let z=b.M[i][b.N];for(const j of b.free)z=minus(z,prod(b.M[i][j],s[j]));s[b.pivs[i]]=z;}flat.push(...s);off+=b.free.length;}return {rank,N,contradiction,solution:flat};};}
function torusSearch(mask,lo,hi,p=1009){const c=torusSetup(mask,hi),md=modContext(p),proj=rows=>rows.map(r=>r.map(md.project));let total=0,rejected=0,exact=0;const candidates=[],degreeCounts=[];
for(let h=lo;h<=hi;h++){const {blocks,n,order,pats}=torusData(c,h),modSolve=pairReducer(blocks.map(b=>({N:b.N,inf:proj(b.inf)})),md);let exactSolve=null,hits=0;
for(const u of pats){total++;const mod=modSolve(proj(u.rows));if(mod.rank===mod.N&&mod.contradiction){rejected++;continue;}exact++;if(!exactSolve)exactSolve=pairReducer(blocks,rq);const a=exactSolve(u.rows);if(a.contradiction){rejected++;continue;}if(a.rank!==a.N)throw Error('nonunique '+[mask,h,u.sign,a.rank,a.N]);let z=[],off=0;order.forEach(j=>{z[j]=a.solution.slice(off,off+n[j]);off+=n[j];});const [A,B,C,D]=z;if(!A.at(-1)?.a&&!B.at(-1)?.a)continue;
const trim=p=>{while(p.length>1&&!p.at(-1).a)p.pop();return p;},times=(u,v)=>[psum(pmul(u[0],v[0]),pmul(c.L,pmul(u[1],v[1]))),psum(pmul(u[0],v[1]),pmul(u[1],v[0]))],E=[A.length?A:[zero],B.length?B:[zero]],Y=[C.length?C:[zero],D.length?D:[zero]],polyFactor=P=>[psum(pmul(P,E[0]),[one]),pmul(P,E[1])],F=times(polyFactor(c.B),polyFactor(c.C)),Y2=times(Y,Y).map(q=>pmul(c.delta,q));for(let j=0;j<2;j++)if(trim(F[j]).some((v,i)=>sub(v,coeff(Y2[j],i)).a)||trim(Y2[j]).some((v,i)=>sub(v,coeff(F[j],i)).a))throw Error('invalid norm '+[mask,h]);hits++;candidates.push({mask,degree:h-4,sign:u.sign,A:trim(E[0]).map(fmt),B:trim(E[1]).map(fmt),C:trim(Y[0]).map(fmt),D:trim(Y[1]).map(fmt)});}
degreeCounts.push([h-4,pats.length,hits]);}
return {mask,lo,hi,p,total,rejected,exact,degreeCounts,candidates};}
function descentRank(mask,lo,hi,p=1009){
const c=torusSetup(mask,hi),md=modContext(p),proj=M=>M.map(r=>r.map(md.project)),rows=[],pending=[];let total=0,eliminated=0,descend=0;
for(let h=lo;h<=hi;h++){const d=torusData(c,h),reduce=pairReducer(d.blocks.map(b=>({N:b.N,inf:proj(b.inf)})),md);let e=0,g=0;
 for(const pat of d.pats){total++;const s=reduce(proj(pat.rows));if(s.rank===s.N&&s.contradiction){eliminated++;e++;continue;}const stable=pat.sign.every((sg,i)=>!sg||(c.kappa===1?!c.local[i].om[1].a:!c.local[i].om[0].a));
 if(s.rank===s.N&&stable){descend++;g++;continue;}pending.push({mask,degree:h-4,pattern:pat.sign,rank:s.rank,N:s.N,stable,contradiction:s.contradiction});}
rows.push([h-4,d.pats.length,e,g]);}return {mask,lo,hi,p,total,eliminated,descend,rows,pending};}
export {torusSearch,descentRank};
if(process.argv[1]&&import.meta.url===(await import('node:url')).pathToFileURL(process.argv[1]).href){const [mode,mask,lower,upper]=process.argv.slice(2);const result=(mode==='recover'?torusSearch:descentRank)(Number(mask),Number(lower??4),Number(upper??92));console.log(JSON.stringify(result));}
