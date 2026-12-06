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
function pullbackSetup(mask,maxh){
 const B=[zero,rat(9n),rat(48n)],C0=[8n,105n,432n,576n].map(z=>rat(z)),t0=[rat(-8n),one],Q0=[rat(35n,192n),rat(3n,4n),one];
 const compose=(p,q)=>p.reduceRight((v,c)=>psum(pmul(v,q),[c]),[zero]),trim=p=>{while(p.length>1&&!p.at(-1).a)p.pop();return p;};
 const C=trim(compose(C0,B)),factors=[B,trim(compose(t0,B)),trim(compose(Q0,B))];let delta=[one];for(let j=0;j<3;j++)if(mask&(1<<j))delta=pmul(delta,factors[j]);const lead=delta.at(-1);delta=delta.map(z=>div(z,lead));
 const BC=pmul(B,C),D=pmul(BC.map(z=>mul(z,rat(4n))),delta),L=BC.map(z=>mul(z,rat(2n))),S0=psum(B,C),w=(D.length-1)/2;
 const s=[sqrtRat(D.at(-1))];if(!s[0])throw Error('infinite pole nonsplit');for(let i=1;i<=2*maxh+10;i++){let u=coeff(D,2*w-i);for(let j=1;j<i;j++)u=sub(u,mul(s[j],s[i-j]));s.push(div(u,mul(rat(2n),s[0])));}
 const points=[[33,rat(-9n,96n),rat(1n,96n)],[1,rat(-1n,48n),zero],[1,rat(-1n,6n),zero],[17,rat(-9n,96n),rat(1n,96n)]];
 const local=points.map(([disc,e,f])=>{const d=rat(BigInt(disc)),k=[e,f],plus=(u,v)=>[add(u[0],v[0]),add(u[1],v[1])],times=(u,v)=>[add(mul(u[0],v[0]),mul(d,mul(u[1],v[1]))),add(mul(u[0],v[1]),mul(u[1],v[0]))],neg=u=>[sub(zero,u[0]),sub(zero,u[1])],inv=u=>{const n=sub(mul(u[0],u[0]),mul(d,mul(u[1],u[1])));return [div(u[0],n),div(sub(zero,u[1]),n)]};
 const atK=p=>p.reduceRight((v,c)=>plus(times(v,k),[c,zero]),[zero,zero]),rootD=atK(D);if(rootD[1].a)throw Error('nonscalar local D');const root0=sqrtRat(rootD[0]),root1=disc===1?null:sqrtRat(div(rootD[0],d)),omega=root0?[root0,zero]:root1?[zero,root1]:null,der=omega?times(atK(diff(D)),inv(times([rat(2n),zero],omega))):null;
 const pow=[[one,zero]];for(let i=1;i<=maxh+3;i++)pow.push(times(pow[i-1],k));const x0=atK(L),dx0=atK(diff(L)),zeroK=[zero,zero],s0=atK(S0),ds0=atK(diff(S0));
 const factorsX=[],factorsY=[];for(let j=0;j<=maxh;j++){const dj=j?times([rat(BigInt(j)),zero],pow[j-1]):zeroK;factorsX.push([times(x0,pow[j]),zeroK,plus(times(dx0,pow[j]),times(x0,dj)),zeroK]);factorsY.push([zeroK,pow[j],zeroK,dj]);}
 return {disc,omega,der,plus,times,neg,factorsX,factorsY,constant:[neg(s0),zeroK,neg(ds0),zeroK]};});
 return {delta,B,C,S0,L,w,s,local};}
function pullbackData(ctx,h){const {S0,L,w,s}=ctx,nX=h-7,nY=h-w+1,N=nX+nY,inf=[];for(let e=h;e>=13-h;e--)inf.push([...Array.from({length:nX},(_,j)=>coeff(L,e-j)),...Array.from({length:nY},(_,j)=>sub(zero,j+w>=e?s[j+w-e]:zero)),sub(zero,coeff(S0,e))]);
 const block=ctx.local.map(l=>{const arr=[...l.factorsX.slice(0,nX),...l.factorsY.slice(0,nY),l.constant],cols=l.disc===1?[0]:[0,1],out=[];for(let sign of (l.omega?[-1,0,1]:[0])){const eq=arr.map(z=>{if(!sign)return [z[0],z[1]];const om=sign===1?l.omega:l.neg(l.omega),der=sign===1?l.der:l.neg(l.der);return [l.plus(z[0],l.times(om,z[1])),l.plus(z[2],l.plus(l.times(om,z[3]),l.times(der,z[1])))];});const rows=[];for(let i of [0,1])for(let c of cols)rows.push(eq.map(z=>z[i][c]));out.push({sign,rows});}return out;});
 const patterns=[];for(let a of block[0])for(let b of block[1])for(let c of block[2])for(let d of block[3])patterns.push({sign:[a.sign,b.sign,c.sign,d.sign],rows:[...a.rows,...b.rows,...c.rows,...d.rows]});return {N,nX,nY,inf,patterns};}
function pullbackSearch(mask,lo,hi,p=1009){const ctx=pullbackSetup(mask,hi),md=modContext(p),proj=mat=>mat.map(r=>r.map(md.project));let total=0,excluded=0,exact=0;const candidates=[],degrees=[];
 for(let h=lo;h<=hi;h++){const {N,nX,nY,inf,patterns}=pullbackData(ctx,h);const modSolve=augmented(proj(inf),null,N,md);let exactSolve=null,matches=0;
 for(const pat of patterns){total++;const m=modSolve(proj(pat.rows));if(m.rank===N&&m.contradiction){excluded++;continue;}exact++;if(!exactSolve)exactSolve=augmented(inf,null,N,rq);const r=exactSolve(pat.rows);if(r.contradiction){excluded++;continue;}if(r.rank<N)throw Error('non-isolated '+[mask,h,pat.sign,N,r.rank]);const X=r.solution.slice(0,nX),Y=r.solution.slice(nX);if(!X.at(-1).a)continue;const F=pmul(psum(pmul(ctx.B,X),[one]),psum(pmul(ctx.C,X),[one])),norm=pmul(ctx.delta,pmul(Y,Y));if(F.some((z,i)=>sub(z,coeff(norm,i)).a))throw Error('failed pullback norm');candidates.push({mask,degree:h-8,pattern:pat.sign,x:X.map(fmt),y:Y.map(fmt)});matches++;}
 degrees.push([h-8,patterns.length,matches]);}
 return {mask,lo,hi,p,total,excluded,exact,degrees,candidates};}
function selectActual(o){const B=[zero,rat(9n),rat(48n)],E=psum(B,[rat(-8n)]),Q=psum(psum(pmul(B,B),pmul([rat(3n,4n)],B)),[rat(35n,192n)]);let delta=[one];for(let i=0;i<3;i++)if(o.mask&(1<<i))delta=pmul(delta,[B,E,Q][i]);const L=delta.at(-1);delta=delta.map(v=>div(v,L));const X=o.x.map(s=>{const t=s.split('/').map(BigInt);return rat(t[0],t[1]??1n)});const H=pmul(psum(pmul([rat(8n)],X),[one]),delta);while(H.length&&!H.at(-1).a)H.pop();if(!H.length)return ['0'];if(H.length%2===0)return null;const d=(H.length-1)/2,v=Array(d+1).fill(zero);v[d]=sqrtRat(H.at(-1));if(!v[d])return null;for(let i=d-1;i>=0;i--){let a=H[d+i];for(let j=i+1;j<d;j++)a=sub(a,mul(v[j],v[d+i-j]));v[i]=div(a,mul(rat(2n),v[d]));}if(pmul(v,v).some((t,i)=>sub(t,H[i]).a))return null;return v.map(fmt);}
export {pullbackSearch,selectActual};
if(process.argv[1]&&import.meta.url===(await import('node:url')).pathToFileURL(process.argv[1]).href){const m=Number(process.argv[2]),lo=Number(process.argv[3]??8),hi=Number(process.argv[4]??92);const r=pullbackSearch(m,lo,hi);console.log(JSON.stringify({...r,candidates:r.candidates.map(z=>({...z,remainingSquareRoot:selectActual(z)}))}));}
