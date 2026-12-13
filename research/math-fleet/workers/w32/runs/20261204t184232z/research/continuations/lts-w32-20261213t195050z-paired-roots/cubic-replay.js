function cubicReplay(){
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
const lcm=(a,b)=>abs(a*b)/gcd(a,b), sum=a=>a.reduce((x,y)=>x+y,0n), prod=a=>a.reduce((x,y)=>x*y,1n);
function rat(n,d=1n){if(d===0n)throw Error("zero denom");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const ra=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]), rn=a=>[-a[0],a[1]], rs=(a,b)=>ra(a,rn(b)), rm=(a,b)=>rat(a[0]*b[0],a[1]*b[1]), rd=(a,b)=>rat(a[0]*b[1],a[1]*b[0]), rp=(a,k)=>rat(a[0]**BigInt(k),a[1]**BigInt(k));
function nullspace(matrix){
let a=matrix.map(x=>x.map(y=>[...y])), m=a.length,n=a[0].length,i=0, piv=[];
for(let j=0;j<n&&i<m;j++){
let t=a.findIndex((row,k)=>k>=i&&row[j][0]!==0n);if(t<0)continue;[a[i],a[t]]=[a[t],a[i]];
let p=a[i][j];a[i]=a[i].map(x=>rd(x,p));
for(let k=0;k<m;k++)if(k!==i){let f=a[k][j];if(f[0]!==0n)a[k]=a[k].map((x,l)=>rs(x,rm(f,a[i][l])))}
piv.push(j);i++;
}
let out=[];for(let j=0;j<n;j++)if(!piv.includes(j)){let x=Array.from({length:n},()=>rat(0n));x[j]=rat(1n);piv.forEach((p,i)=>x[p]=rn(a[i][j]));out.push(x)}return out
}
const prime=n=>{if(n<2n)return false;for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return true};
const nextprime=n=>{do{n++}while(!prime(n));return n};
function factors(n){n=abs(n);let s=[];for(let p=2n;p*p<=n;p++)if(n%p===0n){s.push(p);while(n%p===0n)n/=p}if(n>1n)s.push(n);return s}
const mod=(a,b)=>(a%b+b)%b;
function inv(a,b){let x=1n,y=0n,A=mod(a,b),B=b;while(B){let q=A/B;[A,B]=[B,A-q*B];[x,y]=[y,x-q*y]}if(A!==1n)throw Error("inverse");return mod(x,b)}
function crt(mods,rem){let x=0n,M=1n;for(let i=0;i<mods.length;i++){let p=mods[i],t=mod((rem[i]-x)*inv(M,p),p);x+=M*t;M*=p}return [x,M]}
const ga=(a,b)=>[a[0]+b[0],a[1]+b[1]], gn=a=>[-a[0],-a[1]], gm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], norm=a=>a[0]*a[0]+a[1]*a[1], key=a=>a.join(",");
const phys=(d,w)=>[sum(d.map((z,j)=>z[0]*w[j])),sum(d.map((z,j)=>z[1]*w[j]))];
function palette(A,B){
if(A.length!==B.length||new Set([...A,...B].map(key)).size!==A.length+B.length)throw Error("points");
let V=new Set(),pins=[];
for(let c=0;c<2;c++){let p=0;for(let x of [A,B][c]){let counts=new Map();for(let y of [B,A][c]){let L=norm(ga(x,gn(y)));V.add(L);let k=(counts.get(L)||0)+1;counts.set(L,k);p=Math.max(p,k)}}pins.push(p)}
return [V.size,[...V].reduce(gcd,0n),pins]
}
function setup(r){
let b=2*r+2,pairs=[];
for(let t=2;t<b+2;t++){let s=BigInt(t),u=rat(-3n*(1n+s),1n+s+s*s);pairs.push([ra(rat(1n),u),ra(rat(1n),rm(rat(s),u))])}
let flat=pairs.flat(), D=flat.map(x=>x[1]).reduce(lcm,1n);
for(let p=2n;p<=BigInt(2*b);p++)if(prime(p))D*=p;
let roots=pairs.map(z=>z.map(x=>x[0]*(D/x[1])));
let third=pairs.map(([u,v])=>rn(ra(u,v)));
let values=third.map(t=>rs(rp(t,3),rm(rat(3n),t)));
let mat=[];for(let k=0;k<r;k++)for(let l=0;l<2;l++)mat.push(values.map((a,j)=>rm(rp(a,k),rp(third[j],l))));
let ns=nullspace(mat);if(ns.length!==2)throw Error("nullspace");
let scale=ns.flat().map(z=>z[1]).reduce(lcm,1n);
let h=roots.map((_,j)=>ns.map(v=>v[j][0]*(scale/v[j][1])));
if(h.some(z=>norm(z)===0n))throw Error("zero local");
const cubic=x=>x*x*x-3n*D*D*x;
let vals=roots.map(([u,v])=>{if(cubic(u)!==cubic(v))throw Error("cubic");return cubic(u)});
for(let k=0;k<r;k++)for(let l=0;l<2;l++){
if(sum(h.map((z,j)=>z[l]*vals[j]**BigInt(k)))!==0n)throw Error("moment");
if(sum(h.map((z,j)=>z[l]*(-roots[j][0]-roots[j][1])*vals[j]**BigInt(k)))!==0n)throw Error("moment 2");
}
let C=Array.from({length:r},(_,k)=>D**3n*3n**(2n**BigInt(k)));
let signs=Array.from({length:2**r},(_,m)=>Array.from({length:r},(_,k)=>((m>>(r-1-k))&1)?1n:-1n));
const G=(a,s)=>s.reduce((z,e,k)=>gm(z,[a,e*C[k]]),[1n,0n]);
let targets=signs.map(s=>h.map((z,j)=>gm(z,G(vals[j],s))));
for(let j=0;j<b;j++){let local=targets.map(d=>d[j]),set=new Set(local.map(key));if(set.size!==local.length||local.some(z=>set.has(key(gn(z)))||["0,0","1,0","0,1","2,0"].includes(key(z))))throw Error("local")}
let bad=new Set(factors(D));for(let i=0;i<flat.length;i++)for(let j=i+1;j<flat.length;j++)for(let p of factors(rs(flat[i],flat[j])[0]))bad.add(p);
let mods=[...bad].sort((a,b)=>a<b?-1:a>b?1:0),rem=mods.map(p=>{for(let x=0n;x<p;x++)if(roots.flat().every(u=>mod(x-u,p)!==0n))return x;throw Error("CRT forbidden")});
let selected=[],p=mods.reduce((a,b)=>a>b?a:b,BigInt(2*b))+100n;
for(let [u,v] of roots){p=nextprime(2n*p);while(p%4n!==1n||mods.includes(p))p=nextprime(p);selected.push(p);mods.push(p);rem.push(mod(u,p))}
let [T0,step]=crt(mods,rem);
let maxd=targets.flat().map(([x,y])=>abs(x)+abs(y)).reduce((a,b)=>a>b?a:b,0n)+3n;
let maxroot=roots.flat().map(abs).reduce((a,b)=>a>b?a:b,0n);
let bound=4n*BigInt(b)*(maxd+maxroot+1n)+16n*prod(C.map(c=>c+1n))**2n;
let T=T0+step*((bound>T0?(bound-T0)/step:0n)+1n);
let Q=roots.map(([u,v])=>(T-u)*(T-v)),P=prod(Q),w=Q.map(q=>P/q);
for(let i=0;i<b;i++)for(let j=i+1;j<b;j++)if(gcd(Q[i],Q[j])!==1n)throw Error("coprime");
if(Q.some((q,j)=>q%selected[j]!==0n||q<=2n*maxd)||2n*maxd*sum(w)>=P)throw Error("height");
let H=phys(h,w),Y=cubic(T),V=targets.map(d=>phys(d,w));
if(V.some((v,k)=>key(v)!==key(gm(H,G(Y,signs[k]))))||new Set(V.map(norm)).size!==1||norm(H)===0n)throw Error("actual equalities");
if(r===1){let gram=d=>d.flatMap((z,i)=>d.slice(i+1).map(u=>z[0]*u[0]+z[1]*u[1])).join(",");if(gram(targets[0])===gram(targets[1]))throw Error("Gram")}
let t=[w[0],0n],A=[[0n,0n],...V.map(v=>ga(t,gn(v))),...w.slice(1).map(x=>[0n,x])],B=[...V,...w.map(x=>[x,0n])];
let [k,g,pins]=palette(A,B);
if(g!==1n||Math.min(...pins)<2**r||w.some((x,j)=>x*x%selected[j]===0n||w[(j+1)%b]**2n%selected[j]!==0n))throw Error("primitive");
let [kc,gc,pc]=palette(V.map(gn),V);if(kc!==(3**r+1)/2||pc.some(x=>x!==1))throw Error("core");
let record={r,b,n:A.length,palette:k,gcd:Number(g),pins,core_n:V.length,core_palette:kc,core_pins:pc,selected:selected.map(Number),subperiod:true};
if(r===1){
let alph=roots.map((_,j)=>{let ds=targets.map(d=>d[j]);return j===0?[[0n,0n],...ds,[1n,0n],[0n,1n],[2n,0n]]:[[0n,0n],[0n,1n],[2n,0n],[1n,0n],...ds]});
let M0=1n;for(let j=1n;j<=BigInt(2*b);j++)M0=lcm(M0,j);
let T1=1n+M0*(1n+T/M0),Q1=roots.map((_,j)=>(T1+M0*BigInt(2*j))*(T1+M0*BigInt(2*j+1))),P1=prod(Q1),w1=Q1.map(z=>P1/z);
record.full=[];
for(let ww of [w,w1]){let pts=[[],[]];function visit(j,c,z){if(j===b){pts[c].push(z);return}for(let i=0;i<6;i++)visit(j+1,(c+Math.floor(i/3))%2,ga(z,[alph[j][i][0]*ww[j],alph[j][i][1]*ww[j]]))}
visit(0,0,[0n,0n]);let pp=palette(...pts);if(pp[1]!==1n)throw Error("full primitive");record.full.push({n:pts[0].length,palette:pp[0],gcd:Number(pp[1]),pins:pp[2]})}
}
return record
}
return Array.from({length:5},(_,k)=>setup(k+1))
}
console.log(JSON.stringify(cubicReplay()));
