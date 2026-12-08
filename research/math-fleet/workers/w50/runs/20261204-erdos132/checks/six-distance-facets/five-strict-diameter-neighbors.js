'use strict';
function parametric(q,I){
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

 const one=[1n],x=[0n,1n],s2=[1n,0n,-1n],T=[one,x],U=[[],one],m=I.at(-1);
 for(let j=2;j<=m;j++){T.push(sub(sc(mul(x,T[j-1]),2),T[j-2]));U.push(sub(sc(mul(x,U[j-1]),2),U[j-2]));}
 const ord=new Set();for(const i of I)for(const j of I)if(i>j)ord.add(i-j);
 const K=[one,...[...ord].sort((a,b)=>a-b).map(i=>sc(sub(one,T[i]),2))],bad=[s2,...K];
 if(K.length<q-1||K.length>q)throw Error('unsupported');
 for(let i=0;i<K.length;i++)for(let j=0;j<i;j++)bad.push(sub(K[i],K[j]));
 const bound=BigInt(m*m),lo=[bound-1n,bound],den=[bound,bound];
 const rangeCache=new Map();
 function possible(f){const id=key(f);if(rangeCache.has(id))return rangeCache.get(id);
   let t=[],w=one;for(let i=f.length-1;i>=0;i--){t=add(mul(t,lo),sc(w,f[i]));w=mul(w,den);}
   const ok=t.some(x=>x<0n)&&t.some(x=>x>0n);rangeCache.set(id,ok);return ok;
 }
 function refine(L,eqs){if(L===null)return restrict(null,eqs);if(eqs.some(p=>!p.length))return L;
   return unique(L.flatMap(f=>eqs.map(g=>gcd(f,g)))).filter(possible);
 }
 const rows=[];let attempts=0;
 for(let h=0;h<5;h++)for(let j=h+1;j<5;j++)for(let k=j+1;k<5;k++){
   if(K.length===q&&(h!==0||j!==1||k!==2))continue;
   const i=I[h],l=I[j],n=I[k],a=sub(T[l],T[i]),b=sub(U[l],U[i]),c=sub(T[n],T[i]),e=sub(U[n],U[i]),D=sub(mul(a,e),mul(b,c)),H=sc(mul(s2,mul(D,D)),4),F=sc(mul(D,s2),4),known=K.map(v=>mul(H,v));
   for(let t=0;t<K.length;t++)for(let u=0;u<K.length;u++)for(let v=0;v<K.length;v++){
    attempts++;const du=sub(K[t],K[u]),dv=sub(K[t],K[v]),X=sub(mul(du,e),mul(b,dv)),Y=sub(mul(a,dv),mul(du,c)),R=add(mul(s2,mul(X,X)),mul(Y,Y));
    const P=I.map(j=>sub(add(R,H),mul(F,add(mul(X,T[j]),mul(Y,U[j]))))),all=[R,...P];
    let L=restrict(null,[sub(P[h],known[t])]);
    for(const f of [...bad,D,...all]){if(L&&!L.length)break;L=exclude(L,f);}
    if(L)L=L.filter(possible);if(L&&!L.length)continue;
    let union=[];
    for(const E of (K.length===q?[null]:all)){
      let C=L;const opts=E?[...known,E]:known;
      for(const z of all){C=refine(C,opts.map(f=>sub(z,f)));if(C&&!C.length)break;}
      if(C===null){union=null;break;}union.push(...C);
    }
    if(union!==null)union=unique(union).filter(possible);
    if(union===null||union.length)rows.push({X,Y,D,R,H,L:union,labels:[h,j,k,t,u,v]});
   }
 }
 const parts=[];
 for(const row of rows)for(let f of row.L||[]){for(let i=0;i<parts.length&&f.length>1;i++){const h=parts[i],d=gcd(f,h);if(d.length<=1)continue;f=quo(f,d);if(!same(h,d)){parts[i]=d;parts.push(quo(h,d));}}if(f.length>1)parts.push(f);}
 function countPart(p){
   function vanishes(f){return !f.length||(p&&same(gcd(f,p),p));}
   const V=[];
   for(const row of rows){if(row.L!==null&&(!p||!row.L.some(f=>vanishes(f))))continue;
     if(V.some(v=>vanishes(sub(mul(v.X,row.D),mul(row.X,v.D)))&&vanishes(sub(mul(v.Y,row.D),mul(row.Y,v.D)))))continue;
     V.push(row);
   }
   return {count:V.length,onRadius:V.filter(v=>vanishes(sub(v.R,v.H))).length,labels:V.map(v=>v.labels)};
 }
 return {q,I,known:K.length,attempts,raw:rows.length,generic:countPart(null),parts:parts.filter(possible).map(f=>({p:f.map(String),...countPart(f)}))};
}

const fs=require('node:fs'),path=require('node:path');
const q=6,r=JSON.parse(fs.readFileSync(path.join(__dirname,'diameter-neighbor-angular-rulers.json'),'utf8')).find(x=>x.q===5);
const result=[Array.from({length:5},(_,i)=>i),...r.shapes.map(s=>s.split(',').map(Number))].map(I=>parametric(q,I));
if(result.some(v=>Math.max(v.generic.count,...v.parts.map(w=>w.count))>4))throw Error('larger observer pool');
console.log(JSON.stringify(result,null,2));
