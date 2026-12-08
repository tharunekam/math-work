import { pathToFileURL } from 'node:url';

// Integer coefficients in k, ascending order. The second basis coordinate is S,
// where S² is the explicit polynomial giving the height of the lower axial switch.
const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
const Z=n=>BigInt(n)?[BigInt(n)]:[], k=[0n,1n];
const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const times=(a,b)=>{const o=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]+=a[i]*b[j];return trim(o)};
const scale=(a,n)=>trim(a.map(t=>t*BigInt(n))),minus=(a,b)=>plus(a,scale(b,-1)), sq=a=>times(a,a);
const one=Z(1), k2=sq(k),G=plus(one,scale(k2,3)),d=scale(minus(one,scale(k2,3)),2),W=minus(sq(d),sq(G)),L=scale(sq(G),6);
const PP=scale(minus(scale(sq(sq(G)),4),sq(W)),3), Z1=minus(d,G),Z0=plus(d,G);
const Q=a=>[a,[]],S=[[],one],zero=Q([]),ONE=Q(one);
const A=(a,b)=>[plus(a[0],b[0]),plus(a[1],b[1])],C=(a,n)=>[scale(a[0],n),scale(a[1],n)],B=(a,b)=>A(a,C(b,-1));
const M=(a,b)=>[plus(times(a[0],b[0]),times(PP,times(a[1],b[1]))),plus(times(a[0],b[1]),times(a[1],b[0]))];
const empty=a=>!a[0].length&&!a[1].length,trimT=a=>{while(a.length&&empty(a.at(-1)))a.pop();return a};
const addT=(a,b)=>trimT(Array.from({length:Math.max(a.length,b.length)},(_,i)=>A(a[i]||zero,b[i]||zero)));
const subT=(a,b)=>addT(a,b.map(x=>C(x,-1)));
const mulT=(a,b)=>{let out=Array.from({length:a.length+b.length},()=>zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]=A(out[i+j],M(a[i],b[j]));return trimT(out)};
function pseudo(f,h) {
  let q=[],r=f;
  while(r.length>=h.length){
    const at=r.length-h.length, lead=r.at(-1), factor=h.at(-1),term=Array(at).fill(zero).concat([lead]);
    q=addT(q.map(z=>M(z,factor)),term);
    r=subT(r.map(z=>M(z,factor)),mulT(term,h));
  }
  return [q,r];
}
const DL=Q(scale(times(d,G),6)), HH=Q(scale(times(d,k),12)),HL=Q(scale(sq(G),3)), WL=Q(scale(W,3)),Y=B(HH,S);
const pts=[[Q(L),zero],[HL,HL],[B(HL,WL),HH],[A(HL,WL),HH],[HL,Y]];
const coordSq=(x,y)=>A(M(x,x),C(M(y,y),3));
const constants=[Q(sq(L)),M(DL,DL),coordSq(HL,Y),coordSq(WL,B(HH,HL)),C(M(B(HL,Y),B(HL,Y)),3),M(C(WL,2),C(WL,2))];
const rows=constants.map((v,i)=>({name:['one','D2','ay','xu','xy','uv'][i],g:0,n:[v],d:[ONE]}));
const den1=[ONE,zero,Q(Z(3))],den2=[Q(sq(Z1)),zero,Q(scale(sq(Z0),3))];
const labels=['c','x','u','v','y'];
for(const [j,[X,Y]] of pts.entries()){
  const h=A(M(DL,DL),coordSq(X,Y)),s=C(M(DL,X),2),y=C(M(DL,Y),-12);
  rows.push({name:'b'+labels[j],g:1,n:[B(h,s),y,C(A(h,s),3)],d:den1});
  rows.push({name:'m'+labels[j],g:2,n:[M(A(h,s),Q(sq(Z1))),M(y,Q(times(Z1,Z0))),M(C(B(h,s),3),Q(sq(Z0)))],d:den2});
}
const lin=(b,a)=>[Q(b),Q(a)];
// Each removed factor is independently forbidden by real sharp-star geometry.
const masks=[['T=0',lin([],one)],['b high',lin(scale(k,-1),one)],['d high',lin(scale(Z1,-1),scale(times(Z0,k),3))],
 ['mirror',[Q(scale(Z1,-1)),zero,Q(scale(Z0,3))]],['first pole',den1],['second pole',den2]];
for(const sign of [-1,1]){
  // tan((lambda ± pi/3)/2)/sqrt(3) = (3k ± 1)/(3(1 ∓ k)).
  const num=plus(scale(k,3),Z(sign)),den=scale(minus(one,scale(k,sign)),3);
  masks.push(['b chord D '+sign,lin(scale(num,-1),den)]);
  masks.push(['d chord D '+sign,lin(scale(times(Z1,den),-1),scale(times(Z0,num),3))]);
}
const differences=[];
for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
 const a=rows[i],b=rows[j];let p=a.g===b.g?subT(a.n,b.n):subT(mulT(a.n,b.d),mulT(b.n,a.d));
 if(!p.length)throw Error('universal coincidence '+i+'/'+j);
 const factors=[];
 for(const [m,div] of masks){
   while(p.length>=div.length){
     const [q,r]=pseudo(p,div);if(r.length)break;
     p=q;factors.push(m);
   }
 }
 differences.push({i,j,p,factors});
}
function test(P,k0){
 // Collect pairwise gcds and check every common triple. A triangle is one of the
 // dependent triples; three edges of a forest lower the number of classes to 13.
 const p=BigInt(P),mod=x=>(x%P+P)%P, binv=x=>{let b=P-2,y=1;x=mod(x);while(b){if(b&1)y=mod(y*x);x=mod(x*x);b>>=1}return y;};
 const val=a=>{let z=0n;for(let i=a.length-1;i>=0;i--)z=(z*BigInt(k0)+a[i])%p;return mod(Number(z))};
 const pp=val(PP);let ss=-1;for(let i=1;i<P;i++)if(mod(i*i)===pp){ss=i;break}if(ss<0)throw Error('no square root');
 const ev=z=>mod(val(z[0])+ss*val(z[1]));
 const norm=a=>{while(a.length&&!a.at(-1))a.pop();return a},mon=a=>{if(!a.length)return [];const il=binv(a.at(-1));return a.map(z=>mod(z*il))};
 const rem=(a,b)=>{let r=a.slice();while(r.length>=b.length){let d=r.length-b.length,s=mod(r.at(-1)*binv(b.at(-1)));for(let i=0;i<b.length;i++)r[i+d]=mod(r[i+d]-s*b[i]);norm(r)}return r};
 const gcd=(a,b)=>{while(b.length){let r=rem(a,b);a=b;b=r}return mon(a)};
 let list=differences.map(({i,j,p})=>({i,j,p:norm(p.map(ev)),degree:p.length-1}));
 for(const q of list)if(q.p.length!==q.degree+1)throw Error('degree drop: '+[q.i,q.j]);
 let nontriv=0,triples=0,bad=[];
 for(let i=0;i<list.length;i++)for(let j=0;j<i;j++){
  let g=gcd(list[i].p,list[j].p);if(g.length<=1)continue;nontriv++;
  for(let k=0;k<j;k++){
   const l=gcd(g,list[k].p);if(l.length<=1)continue;triples++;
   const parents=rows.map((_,q)=>q);function root(x){return parents[x]===x?x:root(parents[x]);}
   const edgeList=[list[i],list[j],list[k]];
   for(const {i,j} of edgeList)parents[root(i)]=root(j);
   if(new Set(parents.map((_,i)=>root(i))).size<14)bad.push([i,j,k,l,edgeList.map(t=>[rows[t.i].name,rows[t.j].name])]);
  }
 }
 return {prime:P,k:k0,S:ss,rows:rows.map(r=>r.name),differences:list.length,nontriv,triples,bad};
}

for(let divisor=2;divisor*divisor<=1009;divisor++)if(1009%divisor===0)throw Error('nonprime modulus');
const result=test(1009,2);
result.maximumCoefficientWeight=Math.max(...differences.flatMap(d=>d.p.map(([a,b])=>Math.max(a.length-1,b.length?b.length+3:-1))));
result.maximumLeafDegree=Math.max(...differences.map(d=>d.p.length-1));
result.removedFactors=differences.reduce((h,d)=>(h[d.factors.length]=(h[d.factors.length]||0)+1,h),{});
if(result.bad.length || result.maximumCoefficientWeight!==21 || result.maximumLeafDegree!==4)throw Error('Failed rank or degree certificate');
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(result,null,2));
}

export { A, B, C, DL, HH, HL, L, M, ONE, PP, Q, WL, Z0, Z1, differences, empty, masks, minus, one, plus, pseudo, rows, scale, sq, times, trim, zero };
