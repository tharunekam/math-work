'use strict';
function familyStars(F,vertical=false,allDiameterModes=false){
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(x=>x*BigInt(k))),sub=(a,b)=>add(a,sc(b,-1)),mul=(a,b)=>{const z=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const gd=(a,b)=>b?gd(b,a%b):a<0n?-a:a, prim=a=>{if(!a.length)return [];let d=a.reduce(gd,0n);if(a.at(-1)<0n)d=-d;return a.map(x=>x/d);}, key=a=>a.join(','), same=(a,b)=>key(a)===key(b);
 const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1);a=prim(sub(sc(a,b.at(-1)),Array(h).fill(0n).concat(sc(b,c))));}[a,b]=[b,a];}return a;};
 const quo=(a,b)=>{if(!b.length)throw Error('zero divisor');const z=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral quotient');z[h]=c;a=sub(a,Array(h).fill(0n).concat(sc(b,c)));}if(a.length)throw Error('inexact quotient');return prim(z);};
 const sf=a=>a.length<=1?a:quo(prim(a),gcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))));
 const unique=v=>[...new Map(v.filter(a=>a.length>1).map(a=>[key(a),a])).values()];
 function restrict(L,eqs){if(eqs.some(a=>!a.length))return L;const eq=unique(eqs.map(sf));if(L===null)return eq;return unique(L.flatMap(f=>eq.map(g=>gcd(f,g))));}
 function exclude(L,bad){if(!bad.length)return [];if(L===null)return null;return unique(L.map(f=>quo(f,gcd(f,bad))));}

 const one=[1n],z=[],square=a=>mul(a,a), [A,B,C,D,E,G]=F.R[0].map(BigInt),[u,v,den]=F.base.map(BigInt);
 if(den!==1n||A*u*u+B*u*v+C*v*v+D*u+E*v+G!==0n)throw Error('invalid conic base');
 const determinant=8n*A*C*G+2n*B*D*E-2n*A*E*E-2n*C*D*D-2n*G*B*B;
 if(!determinant)throw Error('singular projective conic');
 const baseHues=F.K.map(([a,b,c])=>BigInt(a)*u+BigInt(b)*v+BigInt(c));
 if(!baseHues.includes(0n)&&new Set(baseHues).size===5)throw Error('included basepoint');
 const aa=2n*A*u+B*v+D,bb=B*u+2n*C*v+E;
 const den0=vertical?[C]:[A,B,C],grad=vertical?[bb]:[aa,bb],dd=trim(den0),fX=sub(sc(dd,u),vertical?z:grad),fY=sub(sc(dd,v),vertical?grad:mul([0n,1n],grad));
 if(!dd.length){if(!vertical||!bb)throw Error('unprocessed line component');return {verticalEmpty:true,stars:[]};}
 const li=r=>add(add(sc(fX,r[0]),sc(fY,r[1])),sc(dd,r[2]));
 const K=F.K.map(li),Q=sc(dd,F.H),Q9=sc(Q,9),Q3=sc(Q,3),P=F.coords.map(p=>p.map(li));
 // All coordinates P/(3Q) and squared hues K/Q.
 const W=Array.from({length:7},()=>Array(7).fill(-1));let off=0;
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)W[i][j]=W[j][i]=Number(F.word[off++]);const [i,j,k]=F.triangle;
 function sqNorm(x,y){return add(add(mul(x,x),mul(y,y)),mul(x,y));}
 for(let a=0;a<7;a++)for(let b=0;b<a;b++){const [x,y]=P[a].map((s,n)=>sub(s,P[b][n]));if(sub(sqNorm(x,y),mul(Q9,K[W[a][b]])).length)throw Error('wrong family map');}
 const bad=[Q,...K];for(let a=0;a<5;a++)for(let b=0;b<a;b++)bad.push(sub(K[a],K[b]));
 if(bad.some(v=>!v.length))return {verticalEmpty:true,stars:[]};const badAll=bad.reduce(mul,one);
 const memo=new Map();
 function clean(f){if(!f.length)return null;const g=prim(f),id=key(g);if(memo.has(id))return memo.get(id);let p=sf(g);if(p.length>1)p=quo(p,gcd(p,badAll));memo.set(id,p);return p;}
 function restrict(p,f){if(!f||!f.length)return p;return p===null?clean(f):gcd(p,f);}
 function linear(v,idx){return v===5?idx?one:z:idx?z:K[v];}
 const rest=[0,1,2,3,4,5,6].filter(n=>!F.triangle.includes(n)),stars=[];
 for(let ra=0;ra<6;ra++)for(let rb=0;rb<6;rb++)for(let rc=0;rc<6;rc++){
  if(allDiameterModes&&ra===5&&rb===5&&rc===5)continue;
  const X=[],Y=[];for(let e=0;e<2;e++){const t=linear(ra,e),u=linear(rb,e),v=linear(rc,e),c=e?z:Q;
   X.push(add(sub(add(c,t),sc(u,2)),v));Y.push(sub(add(add(c,t),u),sc(v,2)));}
  const c0=sub(sqNorm(X[0],Y[0]),mul(Q9,linear(ra,0))),c1=sub(add(add(mul(sc(X[0],2),X[1]),mul(X[0],Y[1])),add(mul(Y[0],X[1]),mul(sc(Y[0],2),Y[1]))),mul(Q9,linear(ra,1))),
        c2=sqNorm(X[1],Y[1]);
  const first=!c1.length&&!c2.length?clean(c0):null;if(first&&first.length<=1)continue;
  const options=rest.map(n=>{const [px,py]=P[n],u=add(sc(px,2),py),v=add(px,sc(py,2));
   return Array.from({length:6},(_,r)=>{
    const b=sub(mul(Q9,sub(add(K[W[i][n]],linear(ra,0)),linear(r,0))),add(mul(X[0],u),mul(Y[0],v)));
    const a=sub(mul(Q9,sub(linear(ra,1),linear(r,1))),add(mul(X[1],u),mul(Y[1],v)));
    const eq=a.length?add(sub(mul(c0,square(a)),mul(c1,mul(a,b))),mul(c2,square(b))):b;
    return {a,b,p:clean(eq)};
   });});
  const word=Array(7).fill(0);word[i]=ra;word[j]=rb;word[k]=rc;
  function dfs(t,lines,p,count){
   if(t===4){stars.push({word:word.join(''),p:p?p.map(String):null});return;}
   const n=rest[t];for(let r=0;r<6;r++){if(!allDiameterModes&&r===5&&count>=4)continue;const l=options[t][r];let h=l.p?(p?gcd(p,l.p):l.p):p;if(h&&h.length<=1)continue;
    for(const prev of lines){h=restrict(h,sub(mul(l.a,prev.b),mul(prev.a,l.b)));if(h&&h.length<=1)break;}
    if(h&&h.length<=1)continue;word[n]=r;dfs(t+1,[...lines,l],h,count+Number(r===5));
   }
  }
  dfs(0,[],first,[ra,rb,rc].filter(x=>x===5).length);
 }
 return {idx:F.idx,vertical,Q:Q.map(String),K:K.map(f=>f.map(String)),P:P.map(q=>q.map(f=>f.map(String))),stars};
}

module.exports=familyStars;
if(require.main===module){
const fs=require('node:fs'),path=require('node:path');
const families=JSON.parse(fs.readFileSync(path.join(__dirname,'seven-five-family-conics.json'),'utf8'));
const result=families.flatMap(f=>[false,true].map(v=>familyStars(f,v)));
console.log(JSON.stringify(result));
}
