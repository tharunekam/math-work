export function independentSignedGeometry(g,models,forbidden) {
 const S=new Set([1]),nonzero=new Set,holders=new Map;
 for(const h of models)for(const [d,t]of h.cells){if(t===0)S.add(d);else nonzero.add(d);const list=holders.get(d)||[];list.push([h.support,t]);holders.set(d,list);}
 for(const h of holders.values())if(h.length>1&&h.some(q=>q[1]!==0))return false;
 for(let i=1;i<models.length;i++)for(let j=0;j<i;j++){const b=new Set(models[j].space);if(models[i].space.filter(p=>b.has(p)).length>1)return false;}
 for(const[a,b]of[[38,85],[119,1310],[314,1260],[423,460],[870,884]]){if(S.has(a)||S.has(b)){S.add(a);S.add(b);}}
 if([...S].some(x=>nonzero.has(x)||forbidden.has(x)))return false;
 const a=[...S];for(let j=1;j<a.length;j++)for(let i=0;i<j;i++)if([g.rep[g.add(a[i],a[j])],g.rep[g.sub(a[i],a[j])]].some(z=>S.has(z)))return false;
 return true;
}
export function replayCoordinateCapacity(g,initial,joins){
 const p3=[1,3,9,27,81,243,729];
 const add=(a,b)=>p3.reduce((n,p)=>n+p*((Math.floor(a/p)%3+Math.floor(b/p)%3)%3),0),sub=(a,b)=>add(a,add(b,b)),S=new Set(initial);
 if(S.size!==initial.length)throw Error('repeated parent point');
 for(const[a,b,c]of joins){if(a===b||!S.has(a)||!S.has(b)||S.has(c)||g.D[sub(a,b)]!==add(a,add(b,c)))throw Error('false signed capacity join');S.add(c);}
 if(S.size!==28)throw Error('insufficient capacity witness');return joins.length;
}
export function replayPhysicalLineConflict(g,physical,w){
 const {N,add,sub,D}=g,f=w.fragment,p=physical.slice(f*N,(f+1)*N),line=(a,b,c)=>new Set([a,b,c]).size===3&&D[sub(a,b)]===add(a,add(b,c));
 for(const o of w.steps){if(o[0]==='line'){const[,a,b,c,v]=o;if(!line(a,b,c)||p[a]!==1||p[b]!==v||p[c]&&p[c]!==v)throw Error('false forced membership');p[c]=v;}
  else if(o[0]==='exactly27'){const S=new Set(o[1]);if(S.size!==27||[...S].some(q=>p[q]!==1))throw Error('incorrect full plane');for(let i=0;i<N;i++)if(!p[i])p[i]=2;}
  else throw Error('unhandled physical antecedent '+o[0]);}
 if(w.kind!=='different statuses on the two other points of a line')throw Error('unhandled physical terminal');
 const[a,b,c,lb,lc]=w.premises;if(!line(a,b,c)||p[a]!==1||p[b]!==lb||p[c]!==lc||new Set([lb,lc,0]).size!==3)throw Error('false pair mismatch');return true;
}
export function verifyFirstFragment(g,fragment0,certificate) {
 const N=2187,D=g.D,powers=[1,3,9,27,81,243,729];
 const add=(a,b)=>powers.reduce((s,p)=>s+((Math.floor(a/p)%3+Math.floor(b/p)%3)%3)*p,0);
 const neg=a=>add(a,a),sub=(a,b)=>add(a,neg(b)),eqSet=(a,b)=>a.length===b.length&&new Set(a).size===a.length&&a.every(v=>b.includes(v));
 const assert=(b,m)=>{if(!b)throw Error(m);},joint=(a,b)=>{const t=D[sub(a,b)];return t<0?-1:sub(t,add(a,b));};
 function noncol(T){if(new Set(T).size!==3)return false;return T.some((p,i)=>{const a=T[(i+1)%3],b=T[(i+2)%3],z=joint(a,b);return z>=0&&z!==p;});}
 function closed(seed) {
   assert(noncol(seed),'seed collinearity');const s=new Set(seed);
   for(let k=0;k<28;k++){
     const before=s.size,a=[...s].sort((x,y)=>y-x);for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){const z=joint(a[j],a[i]);if(z>=0)s.add(z);}
     assert(s.size<=27,'expected a small independently generated source');
     if(s.size===before)return [...s];
   }throw Error('small source failed to stabilize');
 }
 function node(b) {
   if(b.base){const out=apply(node(b.base),b.operations);assert(eqSet([...out],b.P),'derived donor mismatch');return new Set(b.P);}
   const q=b.source;let orig;
   if(q.kind==='original plane')orig=fragment0;
   else if(q.kind==='vector coset'){const h=g.hosts.find(m=>m.support===q.model[0]&&m.id===q.model[1]);assert(h,'missing assumed vector plane');orig=[0,...h.space,...h.space.map(neg)];}
   else if(q.kind==='closed seed')orig=closed(q.points);
   else throw Error('unrecognized source');
   assert(eqSet(orig.map(x=>sub(x,b.normalizing_origin)),b.P),'translated source mismatch');return new Set(b.P);
 }
 function apply(known,ops){
   for(const o of ops){
     if(o.kind==='join'){const[a,b,z]=o.points;assert(a!==b&&known.has(a)&&known.has(b)&&joint(a,b)===z,'false signed join');known.add(z);continue;}
     assert(o.kind==='glue','unexpected operation');const shifted=new Set([...node(o.donor)].map(x=>add(x,o.translate)));
     assert(noncol(o.shared)&&o.shared.every(x=>known.has(x)&&shifted.has(x)),'unjustified equality');
     for(const z of o.added){assert(shifted.has(z),'donor point missing');known.add(z);}
   }
   return known;
 }
 return [...node(certificate)];
}

