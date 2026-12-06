const abs=a=>a<0n?-a:a;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
function rat(a,b=1n){if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return {a:a/g,b:b/g}}
const add=(u,v)=>rat(u.a*v.b+u.b*v.a,u.b*v.b),sub=(u,v)=>rat(u.a*v.b-u.b*v.a,u.b*v.b),mul=(u,v)=>rat(u.a*v.a,u.b*v.b),div=(u,v)=>rat(u.a*v.b,u.b*v.a);
const zero=rat(0n),one=rat(1n),coeff=(p,j)=>p[j]??zero;
const psum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(coeff(p,i),coeff(q,i)));
function pmul(p,q){const r=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return r}
const at=(p,t)=>p.reduceRight((u,v)=>add(mul(u,t),v),zero),diff=p=>p.slice(1).map((v,i)=>mul(v,rat(BigInt(i+1))));
const fmt=z=>z.b===1n?String(z.a):z.a+'/'+z.b;
function solve(M,N){let row=0,columns=[];for(let j=0;j<N;j++){let k=row;while(k<M.length&&!M[k][j].a)k++;if(k===M.length)continue;[M[row],M[k]]=[M[k],M[row]];const lead=M[row][j];for(let l=j;l<=N;l++)M[row][l]=div(M[row][l],lead);
for(let h=0;h<M.length;h++){if(h===row||!M[h][j].a)continue;let f=M[h][j];for(let l=j;l<=N;l++)M[h][l]=sub(M[h][l],mul(f,M[row][l]));}columns.push(j);row++;}
if(M.some(r=>!r.slice(0,N).some(z=>z.a)&&r[N].a))return null;if(columns.length!==N)throw Error('nonunique linear system');const ans=Array(N).fill(zero);columns.forEach((j,i)=>ans[j]=M[i][N]);return ans;}
const unit={ur:['8','4050','336960','10741248','170201088','1500954624','7707820032','22932357120','36691771392','24461180928'],vr:['45','7272','323136','6013440','54521856','252149760','573308928','509607936']};
function enumerate(){
const D=[0n,32n,420n,1728n,2304n],S0=[8n,106n,432n,576n],L=[0n,16n,210n,864n,1152n],R=[rat(-1n,4n),rat(-1n,6n),rat(-1n,3n)],B=[zero,one],C=[8n,105n,432n,576n].map(v=>rat(v));
const U=unit.ur.map(t=>rat(BigInt(t))),V=unit.vr.map(t=>rat(BigInt(t))),u2=pmul(U,U),dv2=pmul(D.map(t=>rat(t)),pmul(V,V));if(u2.some((v,i)=>sub(v,coeff(dv2,i)).a!==(i===0?64n:0n)))throw Error('unit norm');
const s=[rat(48n)];for(let i=1;i<=32;i++){let d=rat(D[4-i]??0n);for(let j=1;j<i;j++)d=sub(d,mul(s[j],s[i-j]));s.push(div(d,rat(96n)));}
let systems=0;const points=[];for(let d=4;d<=12;d++){const nx=d-3,ny=d-1,N=nx+ny;
const pairs=[...Array.from({length:nx},(_,j)=>[[...Array(j).fill(zero),...L.map(v=>rat(v))],[]]),...Array.from({length:ny},(_,j)=>[[],[...Array(j).fill(zero),one]]),[S0.map(v=>rat(-v)),[]]];
const inf=[];for(let h=d;h>=7-d;h--)inf.push(pairs.map(([S,Y])=>{let v=coeff(S,h);for(let j=0;j<Y.length;j++)if(j+2>=h)v=sub(v,mul(Y[j],s[j+2-h]));return v;}));
const local=R.map(r=>{const om=mul(r,rat(2n)),dom=add(one,at(diff(C),r)),data=pairs.map(([S,Y])=>[at(S,r),at(Y,r),at(diff(S),r),at(diff(Y),r)]);return [-1,0,1].map(sign=>{if(!sign)return [data.map(z=>z[0]),data.map(z=>z[1])];const e=rat(BigInt(sign));return [data.map(z=>add(z[0],mul(e,mul(om,z[1])))),data.map(z=>add(z[2],mul(e,add(mul(dom,z[1]),mul(om,z[3])))))];});});
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){systems++;const solution=solve([...inf,...local[0][i],...local[1][j],...local[2][k]].map(row=>[...row]),N);if(!solution)continue;const X=solution.slice(0,nx),Y=solution.slice(nx);if(!X.at(-1).a)continue;const F=pmul(psum(pmul(B,X),[one]),psum(pmul(C,X),[one])),Y2=pmul(Y,Y);if(Array.from({length:Math.max(F.length,Y2.length)},(_,j)=>sub(coeff(F,j),coeff(Y2,j))).some(z=>z.a))throw Error('non-square');points.push({degree:d-4,finite:[i-1,j-1,k-1],x:X.map(fmt),y:Y.map(fmt)});}}
return {systems,points,unit};}

export {enumerate};
if (process.argv[1] && import.meta.url === (await import('node:url')).pathToFileURL(process.argv[1]).href) console.log(JSON.stringify(enumerate(),null,2));
