function relations(){
 const pt=(a,b)=>[a,b],add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],key=a=>a.join(','),uniq=L=>[...new Map(L.map(x=>[key(x),x])).values()];
 const cart=(S,T,f)=>uniq(S.flatMap(s=>T.map(t=>f(s,t))));
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), rows=new Map(),seen=new Set(),U=[[0,0],[2,0],[0,2]];
 function put([a,b]){if(!a&&!b)return;const g=gcd(Math.abs(a),Math.abs(b));let f=g;while(f%5===0)f/=5;a/=f;b/=f;if(a<0||(!a&&b<0)){a=-a;b=-b;}const h=g/f,dir=key([a/h,b/h]),old=rows.get(dir);if(!old||old.factor<h)rows.set(dir,{a,b,factor:h});}
 const norm=S=>{const v=uniq(S),anchor=v[0];return v.map(x=>sub(x,anchor)).sort(([a,b],[c,d])=>a-c||b-d);};
 function failures(S,transform){S=norm(S.map(transform));const id=JSON.stringify(S);if(seen.has(id))return;seen.add(id);const pairs=cart(S,S,add);for(const u of pairs)for(const v of pairs)put(sub(u,v));}
 const terms=[[0,0,0],[1,0,0],[-1,0,0],[0,1,0],[0,0,-1],[1,0,-1],[-1,1,0],[0,1,-1]], dirs=uniq([[0,0],[2,0],[0,2],[4,0],[0,4],[1,0],[0,1],[-2,0],[0,-2],...terms.flatMap(([d,a,c])=>terms.filter(([D])=>d!==D).map(([D,A,C])=>[-2*(a-A)/(d-D),-2*(c-C)/(d-D)]))]);
 for(let j=0;j<3;j++){
  const frame=U[j],others=U.filter((_,index)=>index!==j).map(r=>sub(r,frame).map(i=>i/2));
  const tr=([a,b])=>[a*others[0][0]+b*others[1][0],a*others[0][1]+b*others[1][1]];
  for(const [d,a,c] of terms)for(const [D,A,C]of terms)if(d===D)put(tr([a-A,c-C]));
  for(const z of dirs){const P=[[0,0],[2,0],z],Q=[[0,0],[0,2],z];for(const S of [P,Q,cart(P,Q,sub)])failures(S,tr);}
 }
 const baseline=[[],...U.map(r=>[r])], opts=U.map((r,i)=>uniq(U.filter((_,j)=>j!==i).map(t=>sub(add(r,r),t))).map(u=>[r,u]).concat([[r]]));
 for(const a of opts[0])for(const b of opts[1])for(const c of opts[2]){
  const sites=[...baseline,a,b,c],diff=[];for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const d=uniq([...sites[i],...sites[j]]);if(d.length)diff.push(d);}
  const seenD=[...new Set(diff.map(d=>JSON.stringify(norm(d))))].map(v=>JSON.parse(v));
  for(const d of seenD)for(const e of seenD){failures(d,x=>x);failures(cart(d,e,sub),x=>x);}
 }
 return [...rows.values()].sort((u,v)=>u.a-v.a||u.b-v.b);
}
const relationsList=relations(),patterns=new Map();
for(const row of relationsList){
 const k=row.a/row.factor,l=row.b/row.factor;
 const sites=[0,l,-k].sort((a,b)=>a-b);
 const gaps=[sites[1]-sites[0],sites[2]-sites[1]].sort((a,b)=>a-b),id=gaps.join(',');
 patterns.set(id,Math.max(patterns.get(id)||1,row.factor));
}
console.log(JSON.stringify({relations:relationsList,gapPatterns:[...patterns].map(([gaps,factor])=>({gaps:gaps.split(',').map(Number),factor}))},null,2));
