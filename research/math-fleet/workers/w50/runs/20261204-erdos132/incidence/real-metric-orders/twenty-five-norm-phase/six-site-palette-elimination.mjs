// All seven six-site three-colour words in certificates/L6.json, frozen at
// alonamit1729/planar-distance-sets@f60293a1805d5574a842e128c09d9d1d884dc78c.
// Lexicographic monomials encode x^a y^b as 64a+b. All coefficients are BigInts.
// Each reduction only forms polynomial combinations and divides by nonzero integers.
// The displayed output is necessary for every planar realization, even without using
// completeness of the calculated Groebner bases. All 6 choices of Gram base are used.
const gcd=(x,y)=>y?gcd(y,x%y):(x<0n?-x:x);const pm=(e,c)=>new Map(c?[[e,BigInt(c)]]:[]);
const add=(a,b,s=1n,e=0)=>{const z=new Map(a);for(const [j,x] of b){if(j%64+e%64>=64)throw Error('monomial packing overflow');const k=j+e,t=(z.get(k)||0n)+s*x;if(t)z.set(k,t);else z.delete(k);}return z;};
const mul=(a,b)=>{let z=new Map();for(const [e,x]of b)z=add(z,a,x,e);return z;};
const lead=a=>Math.max(...a.keys()),prim=a=>{if(!a.size)return a;const l=lead(a),sg=a.get(l)<0n?-1n:1n;let g=0n;for(const x of a.values())g=gcd(x,g);return new Map([...a].map(([e,x])=>[e,x/(g*sg)]));};
const div=(a,b)=>(a>>6)>=(b>>6)&&(a%64)>=(b%64),lcm=(a,b)=>Math.max(a>>6,b>>6)*64+Math.max(a%64,b%64);
function reduce(poly,basis){let a=prim(poly),out=new Map();while(a.size){const u=lead(a),g=basis.find(B=>div(u,lead(B)));if(!g){out.set(u,a.get(u));a.delete(u);continue;}
 const v=lead(g),c=g.get(v),d=a.get(u),h=gcd(c,d);a=add(new Map([...a].map(([k,w])=>[k,w*c/h])),g,-d/h,u-v);
 out=new Map([...out].map(([k,w])=>[k,w*c/h]));if(a.size&&out.size===0)a=prim(a);}return prim(out);}
const grid=(n)=>Array.from({length:n},(_,i)=>i);function comb(a,k){if(k===0)return [[]];return a.flatMap((x,i)=>comb(a.slice(i+1),k-1).map(t=>[x,...t]));}
function groebner(w){const C=[pm(0,1),pm(64,1),pm(1,1)],N=6,ids=grid(N),D=ids.map(()=>ids.map(()=>new Map()));let e=0;for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)D[i][j]=D[j][i]=C[w[e++]];
 const basis=[],pairs=[];function push(z){z=reduce(z,basis);if(!z.size)return;for(const b of basis){const u=lead(z),v=lead(b);if(lcm(u,v)!==u+v)pairs.push([z,b]);}basis.push(z);}
 for(const b of ids){const G=D.map((row,i)=>row.map((v,j)=>add(add(D[b][i],D[b][j]),v,-1n))),T=comb(ids.filter(i=>i!==b),3);for(const I of T)for(const J of T){let det=new Map();for(let s=0;s<3;s++){const q=mul(G[I[1]][J[(s+1)%3]],G[I[2]][J[(s+2)%3]]),r=mul(G[I[1]][J[(s+2)%3]],G[I[2]][J[(s+1)%3]]);det=add(det,mul(G[I[0]][J[s]],add(q,r,-1n)));}push(det);}}
 for(let i=0;i<pairs.length;i++){const [f,g]=pairs[i],u=lead(f),v=lead(g),h=lcm(u,v);push(add(add(new Map(),f,g.get(v),h-u),g,-f.get(u),h-v));}
 const minimal=basis.filter((a,i)=>!basis.some((b,j)=>(i!==j&&(lead(a)!==lead(b)||j<i)&&div(lead(a),lead(b)))));return minimal.map((a,i)=>[...reduce(a,minimal.filter((_,j)=>j!==i))].sort((a,b)=>b[0]-a[0]).map(([e,c])=>{const v=Number(c);if(!Number.isSafeInteger(v))throw Error('output coefficient overflow');return [e>>6,e%64,v];}));}
const words=[[2,[0,0,0,0,0,1,0,0,2,0,2,0,1,1,1]],[82,[0,0,0,1,1,0,1,0,1,1,1,0,2,2,2]],[282,[0,0,1,0,0,0,0,0,1,0,1,0,2,2,2]],[295,[0,0,1,0,0,1,0,0,2,0,2,0,2,2,2]],[6162,[0,1,1,2,2,0,0,0,0,2,2,1,1,2,1]],[8183,[0,1,2,0,2,2,1,2,0,2,1,0,0,1,1]],[11638,[0,1,2,2,1,2,1,1,2,1,0,2,2,0,1]]];
const bases=words.map(([i,w])=>[i,groebner(w)]);
const expected=[[2,[[[1,0,1],[0,1,-1],[0,0,1]],[[0,2,1],[0,1,-5],[0,0,4]]]],[82,[[[1,0,2],[0,1,-1]],[[0,2,1],[0,1,-8],[0,0,4]]]],[282,[[[1,0,1],[0,1,-1],[0,0,1]],[[0,2,1],[0,1,-5],[0,0,4]]]],[295,[[[1,0,1],[0,0,-2]],[[0,2,1],[0,1,-4],[0,0,1]]]],[6162,[[[2,0,1],[0,3,3],[0,2,-11]],[[1,1,1],[0,3,1],[0,2,-4]],[[0,4,1],[0,3,-5],[0,2,5]]]],[8183,[[[1,0,1],[0,2,-1],[0,1,2],[0,0,-1]],[[0,3,1],[0,2,-5],[0,1,6],[0,0,-1]]]],[11638,[[[2,0,1],[1,0,-2],[0,2,-1],[0,0,1]],[[1,1,1],[0,2,1],[0,1,-1]],[[0,3,4],[0,2,-3]]]]];
if(JSON.stringify(bases)!==JSON.stringify(expected))throw Error('unexpected Gram elimination');
const p=1009,mod=x=>(x%p+p)%p, ip=x=>{let z=1;for(let j=0;j<p-2;j++)z=mod(z*x);return z;}, rat=x=>{const[a,b='1']=String(x).split('/');return mod(+a*ip(mod(+b)));};
const strip=a=>{a=a.map(mod);while(a.length&&a.at(-1)===0)a.pop();return a;},plusPoly=(a,b,sg=1)=>strip(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+sg*(b[i]||0))), prodPoly=(a,b)=>{const c=new Array(a.length+b.length).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return strip(c);};
const remPoly=(a,b)=>{a=strip(a);const i=ip(b.at(-1));while(a.length>=b.length){const n=a.length-b.length,q=mod(a.at(-1)*i);for(let j=0;j<b.length;j++)a[n+j]-=q*b[j];a=strip(a);}return a;};
const gcdPoly=(a,b)=>{while(b.length){const d=remPoly(a,b);a=b;b=d;}return a;};
const run=(F,P)=>{const out=P.map(()=>[]);for(let h=0;h<P.length;h++)for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){const a=P[i],b=P[j],c=P[k],s=plusPoly(plusPoly(prodPoly(a,b),prodPoly(a,c)),prodPoly(b,c));const d=plusPoly(plusPoly(s,s),plusPoly(plusPoly(prodPoly(a,a),prodPoly(b,b)),prodPoly(c,c)),-1);const H=plusPoly(prodPoly(P[h],d),prodPoly(prodPoly(a,b),c),-1);if(gcdPoly(F,strip(H)).length>1)out[h].push([i,j,k]);}return out;};
function profiles(P0,prime){
 const m=x=>(x%prime+prime)%prime;
 const inv=x=>{let y=1,a=m(x),n=prime-2;while(n){if(n%2)y=m(y*a);a=m(a*a);n=Math.floor(n/2);}return y;};
 const P=P0.map(m),col=new Map(P.map((x,i)=>[x,i])),out=P.map(()=>({pins:0,visits:0,best:-1,bySize:{}}));
 if(col.size!==P.length||col.has(0))throw Error('singular specialization');
 for(let r=0;r<P.length;r++){const R=P[r];
 for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){const a=P[i],b=P[j],c=P[k],d=m(a+b-c),det=m(4*a*b-d*d);if(m(R*det)!==m(m(a*b)*c))continue;
 if(!det)throw Error('degenerate circumtriangle');
 const v=inv(det),bil=(x,y,z,t)=>m(v*m(m(b*x)*z+m(a*y)*t-m(d*inv(2))*m(x*t+y*z)));
 const pts=[[0,0],[m(2*a),d],[d,m(2*b)]];
 for(const u of P)for(const w of P)for(const q of P){const X=m(a+u-w),Y=m(b+u-q);if(bil(X,Y,X,Y)===u)pts.push([X,Y]);}
 const center=pts.findIndex(([x,y])=>x===a&&y===b);if(center<0)throw Error('missing center');
 const seed=[0,1,2,center],edge=pts.map(([x,y])=>pts.map(([z,t])=>col.get(bil(m(x-z),m(y-t),m(x-z),m(y-t)))??-1));
 const candidates=pts.map((_,i)=>i).filter(i=>!seed.includes(i)&&seed.every(j=>edge[i][j]>=0));
 const initial=seed.reduce((s,v,i)=>s+seed.slice(0,i).filter(w=>edge[v][w]===r).length,0),s=out[r];s.pins++;
 function walk(active,e){const n=seed.length;s.visits++;s.best=Math.max(s.best,e-n);s.bySize[n]=Math.max(s.bySize[n]||0,e);
 for(let j=0;j<active.length;j++){const x=active[j],f=e+seed.filter(y=>edge[x][y]===r).length;seed.push(x);walk(active.slice(j+1).filter(y=>edge[x][y]>=0),f);seed.pop();}}walk(candidates,initial);
 }}return out;
}
const models=[{"i":2,"F":[-4,1],"P":[[1],[-1,1],[0,1]]},{"i":82,"F":[4,-8,1],"P":[[1],[0,"1/2"],[0,1]]},{"i":295,"F":[1,-4,1],"P":[[1],[2],[0,1]]},{"i":6162,"F":[5,-5,1],"P":[[1],[5,-1],[0,1]]},{"i":8183,"F":[-1,6,-5,1],"P":[[1],[1,-2,1],[0,1]]},{"i":11638,"F":[-3,4],"P":[[1],[1,-1],[0,1]]}];
const checks=models.map(({i,F,P})=>{F=F.map(rat);P=P.map(w=>w.map(rat));const thin=run(F,P).flatMap((slots,j)=>slots.length?[]:[j]);const ev=(v,x)=>v.reduceRight((z,w)=>mod(z*x+w),0);const root=Array.from({length:p},(_,j)=>j).find(x=>ev(F,x)===0);if(root==null)throw Error('missing residue root');return {index:i,thin,root,pins:profiles(P.map(w=>ev(w,root)),p)};});
console.log(JSON.stringify({bases,checks},null,2));
