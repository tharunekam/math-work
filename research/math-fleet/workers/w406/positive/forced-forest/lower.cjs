"use strict";
function makeCutoffChecker(math, prime, cap, packing) {
 const S=1n<<100n;const mers=[7,13,17,19,31,61,89].map(e=>[e,(1n<<BigInt(e))-1n]);
 for(const [_,q]of mers)if(q<=BigInt(cap)&&!prime(q))throw Error('Nonprime exponent obstruction');
 function certify(st,q,rows){
   const n=st.X.length+st.c;
   if(st.c>1)throw Error("The 47 branch uses at most one factor of three");
   const by=new Map(),singles=Array(n).fill(null);
   for(const row of rows){
    if(row.q<q||!prime(row.q)||!row.j&&!row.indices.length)continue;
    const ix=row.indices.map(i=>i+st.c);if(row.j)ix.unshift(0);
    const mask=ix.reduce((v,i)=>v|1<<i,0);
    if(by.has(mask))continue;
    const v={q:row.q,weight:2n*S/(row.q-1n),mask,indices:ix,k:row.k,j:row.j,U:row.indices.map(i=>st.X[i])};
    by.set(mask,v);if(ix.length===1)singles[ix[0]]=v;
   }
   const extras=[];
   let sum=singles.reduce((a,t)=>a+(t?t.weight:0n),0n);
   for(const t of by.values()){const gain=t.weight-t.indices.reduce((a,i)=>a+(singles[i]?.weight??0n),0n);if(gain>0n)extras.push([t,gain])}
   extras.sort((a,b)=>a[1]>b[1]?-1:a[1]<b[1]?1:0);
   let used=0;const picked=[];
   for(const [t,gain]of extras){if(t.mask&used)continue;picked.push(t);used|=t.mask;sum+=gain}
   for(const t of singles)if(t&&!(t.mask&used))picked.push(t);
   const m=mers.find(([e,p])=>q<=p&&p<=BigInt(cap)),v=m?3n*((1n<<BigInt(m[0]))-2n):1n;
   const t=(6n*q-1n)>2097153n?6n*q-1n:2097153n;
   const twice=2n*math.K(st),right=(twice-BigInt(st.D))*t*v*S;
   const left=twice*(v*S+(m?8n:0n)*t*S+sum*t*v+t*v);
   if(left<right){
    if(!packing)return null;
    const better=packing(n,[...by.values()],S);
    if(!better)return null;
    const adjusted=twice*(v*S+(m?8n:0n)*t*S+better.lower*t*v+t*v);
    if(adjusted<right)return null;
    return {q:String(q),mersenne:m?.[0]??null,margin:String(adjusted-right),
      weight_den:String(better.den),charges:better.take.map(x=>({q:String(x.q),k:x.k,j:x.j,U:x.U.map(String),shares:String(x.shares)}))};
   }
   return {q:String(q),mersenne:m?.[0]??null,margin:String(left-right),charges:picked.map(x=>({q:String(x.q),k:x.k,j:x.j,U:x.U.map(String)}))};
 }
 return certify;
}
function lowerForest(reader,math,cap,emit=()=>{},external=null,packing=null) {
 const s={cap:typeof cap==="bigint"?String(cap):cap,reference_depth:0,visited:0,reachable:0,priced:0,terminal:0,forced_edges:0,certificates:0,all_successors_forced:0,max_depth:0,depth:{}};
 const limit=external?0:Math.floor(Math.sqrt(cap)),sieve=new Uint8Array(limit+1),small=[],tested=new Map();
 for(let n=2;n<=limit;n++){if(sieve[n])continue;small.push(n);for(let j=n*n;j<=limit;j+=n)sieve[j]=1}
 function prime(q){
   if(q<2n||q>BigInt(cap))return false;if(external){if(!tested.has(q))tested.set(q,external(q));return tested.get(q)}const n=Number(q);
   if(tested.has(n))return tested.get(n);let value=true;
   for(const p of small){if(p*p>n)break;if(n%p===0){value=false;break}}
   tested.set(n,value);return value;
 }
 const certify=makeCutoffChecker(math,prime,cap,packing);
 const root={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},stack=[[root,null,true]];
 let args;reader.observe=(_,__,a)=>{args=a};
 while(stack.length){
   const [st,parent,active]=stack.pop(),old=reader.step(st,parent),pre=s.visited++;
   s.reference_depth=Math.max(s.reference_depth,45-st.level);let needed=0,proof=null;
   if(active){s.reachable++;const depth=45-st.level;s.max_depth=Math.max(s.max_depth,depth);s.depth[depth]=(s.depth[depth]??0)+1;
    if(old.terminal)s.terminal++;else{s.priced++;
     for(let i=old.children.length-1;i>=0;i--){const q=BigInt(old.children[i].b);if(!prime(q))continue;
      const cert=certify(st,q,args.rows);if(!cert)continue;needed=i+1;s.certificates++;
      if(needed===old.children.length)s.all_successors_forced++;
      proof={preorder:pre,state:st,threshold:cert,children:old.children.slice(0,needed).filter(ch=>prime(BigInt(ch.b)))};
      break;}
    }
   }
   if(active) emit(proof||{preorder:pre,state:st,threshold:null,children:[]});
   for(let i=old.children.length-1;i>=0;i--){const ch=old.children[i],activeChild=active&&i<needed&&prime(BigInt(ch.b));if(activeChild)s.forced_edges++;stack.push([ch,old.z,activeChild])}
 }
 if(s.visited!==369516||s.reachable!==s.forced_edges+1)throw Error('Incomplete reference forest or dependent closure');
 s.trial_primality_values=tested.size;return s;
}
module.exports={lowerForest,makeCutoffChecker};
