'use strict';
function compileTrace(word,N,gramAlgebra,maxDegree=6,requested=null){
 const trace={targets:[]},alg=gramAlgebra(word,N,trace);let eliminants=[],degree=3;
 if(requested){trace.targets=alg.consequences(requested);
   for(;trace.targets.some(x=>!x)&&degree<=maxDegree;){alg.close(degree);trace.targets=alg.consequences(requested);if(trace.targets.some(x=>!x))degree++;}
   if(trace.targets.some(x=>!x))throw Error('incomplete requested consequences');
 }else{eliminants=alg.eliminants();
   for(;eliminants.some(x=>!x)&&degree<=maxDegree;){alg.close(degree);eliminants=alg.eliminants();if(eliminants.some(x=>!x))degree++;}
   if(eliminants.some(x=>!x))throw Error('incomplete polynomial consequences');}
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,integer=(n,m=0)=>new Map([[m,BigInt(n)]]),one=integer(1);
 function put(p,m,z){if(!z)return;z+=(p.get(m)||0n);if(z)p.set(m,z);else p.delete(m);}
 function add(p,q,c=1n){const r=new Map(p);for(const [m,z]of q)put(r,m,c*z);return r;}
 function times(p,q){const r=new Map();for(const [m,x]of p)for(const [k,y]of q)put(r,m+k,x*y);return r;}
 const memo=new Map();
 function flat(node){if(memo.has(node))return memo.get(node);let o;
   if(node.kind==='minor'||node.kind==='factor')o={d:1n,t:new Map([[node,one]])};
   else if(node.kind==='shift'){const a=flat(node.a);o={d:a.d,t:new Map([...a.t].map(([k,p])=>[k,new Map([...p].map(([m,v])=>[m+node.k,v]))]))};}
   else if(node.kind==='lin'){
    const a=flat(node.left),b=node.beta?flat(node.right):{d:1n,t:new Map()},D=a.d/gcd(a.d,b.d)*b.d;let den=D*node.d;
    const T=new Map();for(const [t,mul]of [[a,D/a.d*node.alpha],[b,D/b.d*node.beta]])for(const [k,p]of t.t){
      let q=T.get(k);if(!q){q=new Map();T.set(k,q);}for(const [m,v]of p)put(q,m,mul*v);}
    let g=den<0n?-den:den;for(const [k,p]of T){if(!p.size){T.delete(k);continue;}if(g!==1n)for(const v of p.values())g=gcd(g,v);}
    if(den<0n)g=-g;if(g!==1n){den/=g;for(const p of T.values())for(const [m,v]of p)p.set(m,v/g);}
    o={d:den,t:T};
   }else throw Error('unbound ancestry');memo.set(node,o);return o;
 }
 const primes=[2,3,5,7,11],key=m=>primes.reduce((z,p,i)=>z*p**(Math.floor(m/16**i)%16),1);
 const entries=p=>[...p].map(([m,z])=>[key(m),String(z)]).sort((a,b)=>a[0]-b[0]);
 const minors=[],rows=[],targetIds=[],seen=new Map(),raws=new Map();
 function material(node){if(seen.has(node))return seen.get(node);
   if(node.kind==='minor'){if(!raws.has(node.code)){raws.set(node.code,minors.length);minors.push(node.code);}const i={minor:raws.get(node.code)};seen.set(node,i);return i;}
   if(node.kind!=='factor')throw Error('expected a division boundary');const id=make(node.p,node.factors,flat(node.a));seen.set(node,id);return id;
 }
 function make(p,factors,expr){const parts=[];let rhs=new Map();for(const [node,w]of expr.t){parts.push([material(node),entries(w)]);rhs=add(rhs,times(w,node.p));}
   const factorPolys=factors.map(([x,y])=>y<0?integer(1,x):add(integer(1,x),integer(1,y),-1n));const lhs=factorPolys.reduce(times,times(integer(expr.d),p));
   if(add(lhs,rhs,-1n).size)throw Error('invalid exact derivation');
   const id={row:rows.length};rows.push({scale:String(expr.d),result:entries(p),factors:factorPolys.map(entries),terms:parts});return id;
 }
 for(const p of trace.targets){if(!p)throw Error('missing target');targetIds.push(make(p,[],flat(p.derivation)));}const n=minors.length;
 const result=rows.map((r,i)=>({...r,terms:r.terms.map(([ref,w])=>[ref.row===undefined?i+ref.minor:i-1-ref.row,w])}));
 return {word,N,degree,eliminants,...(requested?{sparseGoals:trace.targets.map(entries)}:{}),minors,rows:result,targetPoolIndices:targetIds.map(t=>rows.length-1-t.row)};
}
module.exports=compileTrace;
