'use strict';
const {integerPolynomials}=require('./verify_eight_seven_chords.js');
function fullTriangleSeedKernel(poly,tag,sign,contextOnly=false){
 const {add:A,sub:U,mul:M,gcd,quo,prim}=poly,c=k=>k?[BigInt(k)]:[],sc=(f,k)=>M(f,c(k)),D=[1n,0n,3n],a=[D,[]],u=[[1n,-2n,-3n],[0n,4n]],rot=([x,y])=>[sc(A(x,y),-1),x],P=[a,rot(a),rot(rot(a)),u,rot(u),rot(rot(u))];
 const norm=(x,y)=>A(A(M(x,x),M(x,y)),M(y,y)),pn=P.map(([x,y])=>[A(sc(x,2),y),A(x,sc(y,2))]),L=[sc(D,3),...P.slice(3).map(([x,y])=>U(sc(D,2),A(sc(x,2),y)))];
 const baseGcd=gcd,smallPrime=65521;
 function quickGcd(f,g){if(f.length<=1||g.length<=1||f.length<4&&g.length<4)return baseGcd(f,g);const red=a=>{const v=a.map(x=>Number((x%65521n+65521n)%65521n));while(v.length&&!v.at(-1))v.pop();return v;};let a=red(f),b=red(g);if(a.length!==f.length&&b.length!==g.length)return baseGcd(f,g);while(b.length){while(a.length>=b.length){const j=a.length-b.length,x=a.at(-1),y=b.at(-1);for(let i=0;i<a.length;i++)a[i]=((a[i]*y-(b[i-j]||0)*x)%smallPrime+smallPrime)%smallPrime;while(a.length&&!a.at(-1))a.pop();}[a,b]=[b,a];}if(a.length===1)return [1n];return baseGcd(f,g);}
 const [kind,i,j,l,n]=tag,pr=kind==='pair'?i:l,kr=kind==='pair'?l:n,aa=U(pn[j][0],pn[i][0]),bb=U(pn[j][1],pn[i][1]),cc=kind==='pair'?U(L[l],L[n]):[],v=U(A(M(aa,aa),M(bb,bb)),M(aa,bb)),v2=sc(v,2),G=M(v2,D),G2=M(G,G),gap=U(M(cc,D),A(M(aa,P[pr][0]),M(bb,P[pr][1]))),dir=[sc(bb,-1),aa],normal=[U(sc(aa,2),bb),U(sc(bb,2),aa)],delta=U(sc(M(M(v,D),L[kr]),4),sc(M(gap,gap),3));
 function isqrt(n){if(n<0n)return null;if(!n)return 0n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const b=(a+n/a)>>1n;if(b>=a)return a*a===n?a:null;a=b;}}
 function sqrtPoly(f){if(!f.length)return [];if(f.length%2===0)return null;let d=(f.length-1)/2,r=Array(d+1).fill(0n);r[d]=isqrt(f.at(-1));if(r[d]===null)return null;for(let i=d-1;i>=0;i--){let z=f[d+i]||0n;for(let a=i+1;a<d;a++)z-=r[a]*r[d+i-a];let den=2n*r[d];if(z%den)return null;r[i]=z/den;}return U(M(r,r),f).length?null:r;}
 const sq=sqrtPoly(delta),split=sq!==null;if(sign<0&&(!split||!sq.length))return null;
 const zero=[[],[]],Q=f=>[f,[]],add=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])],sub=(a,b)=>[U(a[0],b[0]),U(a[1],b[1])],scale=(a,f)=>[M(a[0],f),M(a[1],f)],mul=(a,b)=>[A(M(a[0],b[0]),M(delta,M(a[1],b[1]))),A(M(a[0],b[1]),M(a[1],b[0]))],N=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y)),normE=z=>z[1].length?U(M(z[0],z[0]),M(delta,M(z[1],z[1]))):z[0],elt=(a,b)=>split?Q(A(a,sc(M(b,sq),sign))):[a,b],pk=f=>f.join(',');
 const [X,Y]=P[pr].map((x,k)=>elt(A(M(v2,x),M(gap,normal[k])),dir[k]));
 const K=L.map(f=>Q(M(f,M(v2,G)))),sp=P.map(([x,y])=>N(sub(X,Q(M(v2,x))),sub(Y,Q(M(v2,y)))));
 for(const e of sp)if(!K.some(d=>!normE(sub(e,d)).length))K.push(e);
 if(!normE(sub(N(X,Y),Q(G2))).length)return null;
 if(contextOnly)return {P,pn,D,v,G,G2,X,Y,K,delta,split,add,sub,scale,mul,N,Q,normE,quickGcd};
 if(K.length!==8)return null;
 const sf=f=>f.length<2?prim(f):quo(prim(f),gcd(f,f.slice(1).map((x,i)=>x*BigInt(i+1)))),unique=arr=>[...new Map(arr.filter(f=>f.length>1).map(f=>[pk(f),f])).values()];
 const need=(L,eq)=>{if(eq.some(f=>!f.length))return L;if(L!==null)return unique(L.flatMap(f=>eq.map(e=>quickGcd(f,e))));return unique(eq.map(f=>sf(poly.without(f,M(D,v)))));},avoid=(v,b)=>!b.length?[]:v===null?null:unique(v.map(f=>quo(f,quickGcd(f,b))));
 const zeroAtBoth=q=>q[1].length?gcd(q[0],q[1]):q[0];
 const bad=[D,v,zeroAtBoth(sub(N(X,Y),Q(G2))),...K.map(zeroAtBoth)];for(let i=0;i<8;i++)for(let j=0;j<i;j++)bad.push(zeroAtBoth(sub(K[i],K[j])));
 const first=pn[0],S=K.map(z=>scale(z,sc(G2,9))),G3=sc(G,3),rows=[];
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
 const x=sub(K[b],K[a]),y=sub(K[c],K[b]),firstTest=normE(sub(N(sub(x,Q(sc(G2,3))),y),S[a]));let L=need(null,[firstTest]);if(L&&!L.length)continue;
 for(let j=3;j<6;j++){const pred=add(scale(x,U(first[0],pn[j][0])),scale(y,U(first[1],pn[j][1])));const tests=K.map(t=>normE(sub(pred,scale(sub(t,K[a]),sc(D,3)))));L=need(L,tests);if(L&&!L.length)break;}
 if(L&&!L.length)continue;
 const seedDistance=N(sub(x,scale(X,G3)),sub(y,scale(Y,G3)));L=need(L,S.map(d=>normE(sub(seedDistance,d))));if(L&&!L.length)continue;
 for(const f of [...bad,zeroAtBoth(sub(N(x,y),Q(sc(M(G2,G2),9))))]){L=avoid(L,f);if(L&&!L.length)break;}if(L===null||L.length)rows.push({a,b,c,L});}
 const atom=[];for(const r of rows)for(let f of(r.L||[])){for(let i=0;i<atom.length&&f.length>1;i++){const z=atom[i],d=quickGcd(z,f);if(d.length<2)continue;f=quo(f,d);if(pk(z)!==pk(d)){atom[i]=d;atom.push(quo(z,d));}}if(f.length>1)atom.push(f);}
 const generic=rows.filter(r=>r.L===null).length,F=atom.map(z=>({f:pk(z),extra:rows.filter(r=>r.L===null||r.L.some(g=>quickGcd(g,z).length===z.length)).length}));
 return {tag,sign,split,generic,rows:rows.length,atoms:F.length,totalUpper:7+Math.max(generic,...F.map(v=>v.extra)),exceptional:F.filter(v=>v.extra>=10)};
}

if(require.main===module){const tag=JSON.parse(process.argv[2]),sign=Number(process.argv[3]||1);if(![1,-1].includes(sign))throw Error('invalid sign');console.log(JSON.stringify(fullTriangleSeedKernel(integerPolynomials(),tag,sign)));}
module.exports={fullTriangleSeedKernel};
