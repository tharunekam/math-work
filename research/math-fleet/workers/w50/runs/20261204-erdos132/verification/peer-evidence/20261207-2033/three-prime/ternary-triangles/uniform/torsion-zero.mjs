export function affineZero(terms,dim=3){
 const D=3**12, mod=(x,n)=>(x%n+n)%n, dot=(v,w)=>v.reduce((r,x,i)=>r+x*w[i],0), gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),scale=(a,v)=>v.map(x=>x*a),sum=(v,w)=>v.map((x,i)=>x+w[i]),neg=v=>scale(-1,v);
 function bez(a,b){if(b===0)return [Math.abs(a),Math.sign(a),0];const [g,x,y]=bez(b,a%b);return [g,y,x-Math.trunc(a/b)*y];}
 const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
 function impose(L,k){
 let n=L.length,V=id(n),r=L.slice();
 for(let j=1;j<n;j++){const a=r[0],b=r[j];if(!b)continue;const [g,s,t]=bez(a,b),v=V[0],w=V[j];V[0]=sum(scale(s,v),scale(t,w));V[j]=sum(scale(-b/g,v),scale(a/g,w));r[0]=g;r[j]=0;}
 if(r[0]<0){V[0]=neg(V[0]);r[0]*=-1;}const g=r[0],h=gcd(g,D);k=mod(k,D);if(k%h)throw Error("insufficient power for rational constants");
 const [one,inv]=bez(g/h,D/h);if(one!==1)throw Error('gcd');
 const root=mod((k/h)*inv,D/h);
 return Array.from({length:h},(_,j)=>({v:scale(root+j*(D/h),V[0]).map(x=>mod(x,D)),columns:V.slice(1)}));}
 let solutions=[],nodes=0;
 function walk(orig,L){nodes++;const groups=new Map;
 for(const term of L){let id=[term.v.join(','),term.h%2,term.c%(D/3)].join('|'),group=groups.get(id);if(!group)groups.set(id,group={term,coeff:[0,0,0]});
 group.coeff[Math.floor(term.c/(D/3))]+=(term.h<2?1:-1);}
 const bad=[...groups.values()].find(g=>!g.coeff.every(x=>x===g.coeff[0]));if(!bad){solutions.push(orig);return;}
 const {term}=bad,seen=new Set;
 for(const candidate of L){if((term.h-candidate.h)%2!==0)continue;let vec=sum(term.v,neg(candidate.v));if(!vec.some(Boolean))continue;
 for(let slot=0;slot<3;slot++){let k=mod(candidate.c-term.c+slot*(D/3),D),v=vec;if(v.find(x=>x)!==undefined&&v.find(x=>x)<0){v=neg(v);k=mod(-k,D);}
  const key=v.join(',')+':'+k;if(seen.has(key))continue;seen.add(key);
  for(const {v:base,columns}of impose(v,k)){function transform(t){return {...t,c:mod(t.c+dot(t.v,base),D),v:columns.map(w=>dot(t.v,w))};}
  walk(orig.map(transform),L.map(transform));}
 }}}
 walk(id(dim).map(v=>({v,c:0})),terms);
 return {D,nodes,solutions};
}
