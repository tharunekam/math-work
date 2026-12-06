// Independent ternary digitwise verification of 36-support domains and every signed coordinate join.
export function replayForcedNativeHull(catalogue,rosters,ci,discovery,rootFacts) {
 const N=2187,P3=[1,3,9,27,81,243,729],plus=(a,b)=>P3.reduce((s,p)=>s+p*((Math.floor(a/p)+Math.floor(b/p))%3),0),neg=a=>P3.reduce((s,p)=>s+p*((3-(Math.floor(a/p)%3))%3),0),sub=(a,b)=>plus(a,neg(b)),rep=a=>Math.min(a,neg(a)),axis=(d,t)=>t?[d,rep(plus(d,t)),rep(sub(d,t))]:[d],dkey=(d,t)=>N*Math.min(...axis(d,t))+t;
 const point=(i,b)=>3*catalogue.rows[i].reduce((v,a)=>3*v+a,0)+(catalogue.phases[i]+b)%3,D=new Int16Array(N).fill(-1);function allow(d,t){for(const v of[d,neg(d)]){if(D[v]>=0&&D[v]!==t)throw Error('different signed totals');D[v]=t;}}
 allow(1,0);for(const[i,j,k]of catalogue.specification){const a=point(i,0),b=point(j,0),c=point(k,1),t=plus(a,plus(b,c));for(const d of [sub(a,b),sub(a,c),sub(b,c)])allow(rep(d),t);}
 for(const k of ci.previous){const d=k/N|0,t=k%N;for(const a of axis(d,t))allow(a,t);}
 const need=new Set(ci.new_signed);const recomputed=[];
 for(const [s,reported,facts] of ci.sources){const kept=[];
  for(const h of rosters[s]){const table=new Map(h.cells),short=new Set([1,...h.short]),long=new Set(h.cells.filter(x=>x[1]).map(x=>x[0]));let ok=true;
   for(const k of ci.previous){const d=k/N|0,t=k%N,ax=axis(d,t);
    if(t===0){short.add(d);continue;}
    for(const a of [...ax,rep(t)])long.add(a);
    if([...ax,rep(t)].some(x=>table.has(x))&&ax.some(x=>table.get(x)!==t)){ok=false;break;}
   }
   for(const[a,b]of [[38,85],[119,1310],[314,1260],[423,460],[870,884],[901,1367]])if(short.has(a)||short.has(b)){short.add(a);short.add(b);}
   if(ok&&[...short].some(x=>long.has(x)||D[x]>0||rootFacts(x,0)))ok=false;
   const vals=[...short];for(let i=0;ok&&i<vals.length;i++)for(let j=0;j<i;j++)if(short.has(rep(plus(vals[i],vals[j])))||short.has(rep(sub(vals[i],vals[j])))){ok=false;break;}
   if(ok)kept.push(h);
  }
  const agreed=kept.map(h=>h.id);if(JSON.stringify(agreed)!==JSON.stringify(reported)||!kept.length)throw Error('physical native catalogue differs');const sets=kept.map(h=>new Set(h.cells.map(([d,t])=>dkey(d,t))));
  for(const k of facts){if(!sets.every(a=>a.has(k)))throw Error('signed consequence absent');need.delete(k);}recomputed.push([s,agreed]);
 }
 if(need.size)throw Error('unjustified new signed entries');for(const k of ci.new_signed){const d=k/N|0,t=k%N;for(const a of axis(d,t))allow(a,t);}
 const[zero,x,y]=discovery.seed;if(zero!==0||new Set([zero,x,y]).size!==3||D[x]<0||sub(D[x],x)===y)throw Error('seed not physically noncollinear');const inside=new Set(discovery.seed);for(const[a,b,d,t,z]of discovery.joins){if(!inside.has(a)||!inside.has(b)||a===b||inside.has(z)||rep(sub(a,b))!==d||D[d]!==t||sub(t,plus(a,b))!==z)throw Error('invalid native signed join');inside.add(z);}
 if(inside.size!==28||discovery.joins.length!==25||!discovery.points.every(x=>inside.has(x)))throw Error('28-point contradiction missing');return{verified:true,models_rebuilt:recomputed,coordinate_joins:discovery.joins.length,distinct_points:inside.size};
}
