'use strict';
const P=require('./projection.js'),Seven=require('./seven-known.js'),St=require('./sturm.js'),I=require('./interval.js');
const {parse}=require('./group-palettes.js'),{data,sub,mul,scale,key,gcd}=P;
const bits=72,unit=1n<<BigInt(bits);
function eqTester(F,root){
 const l=BigInt(root.l),h=BigInt(root.h),memo=new Map();
 function equal(f) {
   if(!f.length)return true;
   const id=key(f);if(memo.has(id))return memo.get(id);
   const g=gcd(F,f);let yes=g.length===F.length;
   if(!yes&&g.length>1){const ss=St.sturm(g);yes=St.variation(ss,l,unit)>St.variation(ss,h,unit)}
   memo.set(id,yes);return yes;
 }
 return equal;
}
function grade(chart,row,root) {
 if(root.count!==1)throw Error('increase root precision');
 const D=data(chart),F=parse(row.p),den=parse(row.c[0]),vs=row.v.map(parse),eq=eqTester(F,root);
 const t=I.interval(Number(BigInt(root.l))/Number(unit),Number(BigInt(root.h))/Number(unit));
 const pin=D.p.map(q=>q.map(v=>I.polynomial(v,t)));
 const d=I.polynomial(den,t),labels=vs.map(v=>I.over(I.polynomial(v,t),d));
 const sites=[];
 const triples=[];
 if(vs.length===8)triples.push([0,1,2]);
 else for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++)triples.push([i,j,k]);
 for(const [i,j,k] of triples) {
   const mat=I.matrices(pin,i,j,k),others=[0,1,2,3,4,5].filter(a=>a!==i&&a!==j&&a!==k);
   for(let a=0;a<vs.length;a++)for(let b=0;b<vs.length;b++)for(let h=0;h<vs.length;h++){
     const vals=[a,b,h],l=vals.map(s=>labels[s]);
     const B=I.dot(mat[0],l),X=I.dot(mat[1],l),Y=I.dot(mat[2],l);
     if(!I.zero(I.radial(t,B,X,Y)))continue;
     const un=[];
     for(const o of others){const v=I.dot(mat[3+o],l);if(!labels.some(z=>I.overlap(z,v)))un.push(v)}
     if(vs.length===8&&un.length||un.length>2||un.length===2&&!I.overlap(...un))continue;
     const c=Seven.cramer(D.p,i,j,k,vals.map(s=>vs[s]),den);
     if(!eq(Seven.radial(c))||eq(sub(c.B,scale(c.M,2))))continue;
     if(eq(c.X)&&eq(c.Y))continue; // count the center separately
     const spokes=Seven.predicted(D.p,c);
     const ids=spokes.map(s=>vs.findIndex(v=>eq(sub(mul(s,den),mul(v,c.M)))));
     const known=ids.map((v,i)=>v<0?-1:i).filter(j=>j>=0),extra=spokes.filter((_,i)=>ids[i]<0);
     if(vs.length===7&&(known.length<4||known[0]!==i||known[1]!==j||known[2]!==k))continue;
     if(vs.length===8&&extra.length)continue;
     if(extra.some(s=>!eq(sub(s,extra[0]))))continue;
     sites.push({pin:[i,j,k],labels:vals,extra:extra[0]||null,c});
   }
 }
 let maximum=sites.length;
 if(vs.length===7){
   const free=sites.filter(s=>!s.extra).length,other=sites.filter(s=>s.extra);
   maximum=free;for(const s of other){maximum=Math.max(maximum,free+other.filter(q=>eq(sub(mul(s.extra,q.c.M),mul(q.extra,s.c.M)))).length)}
 }
 return {candidates:sites.length,maximum,sites,eq};
}
module.exports={grade,eqTester,bits};
