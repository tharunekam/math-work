/* The three irrational fixed-displacement cases of reflected saturation.
   Univariate support arithmetic over the quadratic displacement field Q(d). */
'use strict';
const {field}=require('./six-number-field.js');
function grade(poly){
 const F=field(poly),{zero,one,s:d,add,sub,mul,div,inv,neg,sc,is0,sq,n}=F;
 const trim=p=>{while(p.length&&is0(p.at(-1)))p.pop();return p;},scalar=a=>is0(a)?[]:[a],S=[zero,one];
 const plus=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(p[i]||zero,q[i]||zero)));
 const minus=(p,q)=>plus(p,q.map(neg)),scale=(p,k)=>trim(p.map(v=>mul(v,k)));
 function times(p,q){if(!p.length||!q.length)return [];const a=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]=add(a[i+j],mul(p[i],q[j]));return trim(a);}
 const monic=p=>p.length?scale(p,inv(p.at(-1))):[];
 function division(p,q){if(!q.length)throw Error('zero polynomial');let a=p.slice();const b=Array(Math.max(0,1+p.length-q.length)).fill(zero);
  while(a.length>=q.length){const i=a.length-q.length,k=div(a.at(-1),q.at(-1));b[i]=k;for(let j=0;j<q.length;j++)a[i+j]=sub(a[i+j],mul(k,q[j]));trim(a);}
  return [trim(b),a];
 }
 const exact=(p,q)=>{const [u,r]=division(p,q);if(r.length)throw Error('nondivisor');return u;};
 function gcd(p,q){while(q.length){const t=division(p,q)[1];p=q;q=t;}return monic(p);}
 const sf=p=>p.length<2?monic(p):monic(exact(p,gcd(p,p.slice(1).map((v,j)=>sc(v,j+1)))));
 const key=p=>p.map(v=>v.join()).join('|'),uniq=arr=>[...new Map(arr.filter(p=>p.length>1).map(p=>[key(p),p])).values()];
 const P=[[n(-1),-1],[zero,0],[one,1],[sub(d,one),1],[d,0],[add(d,one),-1]],dist=(x,y)=>plus(scalar(sq(x)),scale(S,n(y*y))),LMap=new Map();
 for(let j=0;j<6;j++)for(let i=0;i<j;i++){const q=dist(sub(P[j][0],P[i][0]),P[j][1]-P[i][1]);LMap.set(key(q),q);}
 const L=[...LMap.values()];if(L.length!==8)throw Error('unexpected fixed displacement palette');
 const avoid=[S,...L];for(let j=0;j<8;j++)for(let i=0;i<j;i++)avoid.push(minus(L[j],L[i]));
 const forbidden=uniq(avoid.map(sf)),atoms=[],R=[];let generic=0;
 const strip=p=>{p=sf(p);for(const f of forbidden)if(p.length>1)p=exact(p,gcd(p,f));return p;};
 function refine(p){let u=p;for(let j=0;j<atoms.length&&u.length>1;j++){
  const a=atoms[j],g=gcd(u,a);if(g.length<2)continue;if(g.length<a.length){atoms[j]=g;atoms.push(exact(a,g));}u=exact(u,g);
 }if(u.length>1)atoms.push(u);}
 const vals=P.map(([x,y])=>dist(x,y));
 for(const r of L)for(const u of L)for(const z of L){
  const x=scale(plus(scalar(sq(d)),minus(r,z)),inv(sc(d,2))),b=minus(scale(plus(plus(scalar(one),S),minus(r,u)),inv(n(2))),x);
  const rows=[[minus(plus(times(S,times(x,x)),times(b,b)),times(S,r))]];
  for(const j of [0,3,5]){const v=minus(plus(r,vals[j]),plus(scale(x,sc(P[j][0],2)),scale(b,n(2*P[j][1]))));rows.push(L.map(h=>minus(v,h)));}
  let pool=null;for(const group of rows){if(group.some(v=>!v.length))continue;const q=uniq(group.map(strip));
   pool=pool===null?q:uniq(pool.flatMap(a=>q.map(b=>gcd(a,b))));if(!pool.length)break;}
  if(pool===null)generic++;else if(pool.length){R.push(pool);pool.forEach(refine);}
 }
 const counts=atoms.map(p=>generic+R.filter(r=>r.some(q=>gcd(p,q).length>1)).length);
 return {displacementPolynomial:poly,generic,atoms:atoms.length,records:generic+R.length,max:Math.max(generic,...counts),surviving:atoms.map((p,i)=>[p.map(v=>v.map(String)),counts[i]]).filter(x=>x[1]>=11)};
}
module.exports={grade};if(require.main===module)for(const f of [[8,10,1],[-4,8,1],[-2,0,1]])console.log(JSON.stringify(grade(f)));
