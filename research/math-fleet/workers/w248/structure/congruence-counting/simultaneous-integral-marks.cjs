'use strict';
function simultaneousMarks(anchors,X,Y,b,minN=1341){
 const canonical=A=>A.find(v=>v)<0?A.map(v=>-v):A;
 function mul(a,v){if(Math.max(...a.map(Math.abs))*Math.max(...v.map(Math.abs))>Number.MAX_SAFE_INTEGER/2)throw Error('integral product bound');const [x,y,z,w]=a,[e,f,g,h]=v,R=[x*e+y*g,x*f+y*h,z*e+w*g,z*f+w*h];if(R.some(t=>!Number.isSafeInteger(t)))throw Error('integral matrix precision');return canonical(R);}
 const inv=([a,b,c,d])=>canonical([d,-b,-c,a]),tr=A=>A[0]+A[3],key=A=>canonical(A).join();
 const same=(a,b)=>key(a)===key(b),I=[1,0,0,1],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const candidates=new Map();for(const a of anchors.slice(0,b+1))for(const y of Y){const g=mul(y,inv(a));candidates.set(key(g),g);}
 const target=new Set(Y.map(key)),survivors=[],stats={candidatePairs:0,integral:0,modulusTests:0,consistent:0};
 const divCache=new Map();function divisors(h){h=Math.abs(h);if(!h)throw Error('unbounded divisor');if(divCache.has(h))return divCache.get(h);
  const out=[];for(let i=1;i*i<=h;i++)if(h%i===0){if(i>=minN)out.push(i);if(i*i!==h&&h/i>=minN)out.push(h/i);}divCache.set(h,out);return out;}
 function differences(A,B,ns){for(const s of [-1,1]){let q=0;for(let j=0;j<4;j++)q=gcd(q,A[j]-s*B[j]);if(!q)throw Error('duplicate exterior value');for(const n of divisors(q))ns.add(n);}}
 function keyMod(A,n){const r=A.map(x=>(x%n+n)%n),s=r.map(x=>x?n-x:0);return r.join()<s.join()?r.join():s.join();}
 function traceOK(t,a,n){return (t-a)%n===0||(t+a)%n===0;}
 function eligible(t,a){return Math.abs(t)===a||Math.abs(t)+a>=minN;}
 for(const U of candidates.values()){const tu=tr(U);if(!eligible(tu,0))continue;
  for(const V of candidates.values()){const tv=tr(V);if(same(V,I)||!eligible(tv,2))continue;const F=inv(V),tw=tr(mul(U,V));if(same(F,V)||!eligible(tw,1))continue;stats.candidatePairs++;
   const C=[[tu,0],[tv,2],[tw,1]].find(([t,a])=>Math.abs(t)!==a),ns=new Set();
   const imgs=[U,V,F].flatMap(q=>X.map(x=>mul(q,x)));
   if(C){const [t,a]=C;for(const v of new Set([t-a,t+a]))for(const n of divisors(v))ns.add(n);}
   else{const outside=[...new Map(imgs.filter(v=>!target.has(key(v))).map(v=>[key(v),v])).values()];
    if(outside.length<=b){stats.integral++;survivors.push({U,V,n:null});continue;}
    const tests=outside.slice(0,b+1);for(let i=0;i<tests.length;i++){for(const y of Y)differences(tests[i],y,ns);for(let j=0;j<i;j++)differences(tests[i],tests[j],ns);}
   }
   for(const n of ns){stats.modulusTests++;if(!traceOK(tu,0,n)||!traceOK(tv,2,n)||!traceOK(tw,1,n)||keyMod(V,n)===keyMod(I,n)||keyMod(V,n)===keyMod(F,n))continue;
    const src=new Set(X.map(a=>keyMod(a,n))),T=new Set(Y.map(a=>keyMod(a,n)));if(src.size!==X.length||T.size!==Y.length)continue;
    const out=new Set();for(const y of imgs){const k=keyMod(y,n);if(!T.has(k))out.add(k);if(out.size>b)break;}if(out.size>b)continue;
    stats.consistent++;survivors.push({U,V,n});
   }
  }
 }
 return {stats,survivors};
}
module.exports={simultaneousMarks};
