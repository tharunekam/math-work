function rank3(seeds){
 const m=(a,p)=>(a%p+p)%p, res=(a,p)=>Number((a%BigInt(p)+BigInt(p))%BigInt(p));
 const primes=[];for(let p=7;p<=997;p++)if(p%3===1&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(i=>p%i))primes.push(p);
 const byD=new Map();for(let s of seeds){if(!byD.has(s.D))byD.set(s.D,new Set());byD.get(s.D).add(s.seed.slice(0,2).join(","));byD.get(s.D).add(s.seed.slice(2).join(","))}
 let results=[];
 for(let [D,ps] of byD){if(ps.size<3)continue;let reps=[...ps].map(s=>s.split(",").map(BigInt)),z=432n*BigInt(D)**2n;
 let lo=0n,hi=1n;while(hi**3n<z)hi*=2n;while(hi-lo>1n){let mid=(hi+lo)/2n;if(mid**3n<z)lo=mid;else hi=mid}if(hi**3n===z)continue;
 for(let i=0;i<reps.length;i++)for(let j=i+1;j<reps.length;j++)for(let k=j+1;k<reps.length;k++){
 let R=[reps[i],reps[j],reps[k]], remain=new Set([1,2,3,4,5,6,7]), rows=[];
 for(let p of primes){if(BigInt(D)%BigInt(p)===0n)continue;let c=res(z,p),roots=[];for(let x=0;x<p;x++)if(x*x*x%p===c)roots.push(x);if(roots.length!==3)continue;
 let inv=x=>{let a=m(x,p),b=p,u=1,v=0;while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1)throw Error("inverse");return m(u,p)};
 let add=(P,Q)=>{if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q;if(x===u&&m(y+v,p)===0)return null;let l=x===u?m(3*x*x*inv(2*y),p):m((v-y)*inv(u-x),p),w=m(l*l-x-u,p);return [w,m(l*(x-w)-y,p)]};
 let squares=Array.from({length:p},()=>[]);for(let y=0;y<p;y++)squares[y*y%p].push(y);let ds=new Set(["O"]),count=1;
 for(let x=0;x<p;x++)for(let y of squares[m(x*x*x-c,p)]){count++;let P=add([x,y],[x,y]);ds.add(P?P.join(","):"O")}
 if(count!==4*ds.size)throw Error("index");
 let pts=R.map(([a,b])=>{let S=a*a+a*b+b*b,P=[res(12n*S,p),res(36n*S*(a+b),p)];if(m(P[1]*P[1]-P[0]**3+c,p))throw Error("seed");return P});
 let killed=[];for(let mask of remain){let S=null;for(let l=0;l<3;l++)if(mask>>l&1)S=add(S,pts[l]);if(!ds.has(S?S.join(","):"O"))killed.push(mask)}
 if(killed.length){killed.forEach(x=>remain.delete(x));rows.push({p,groupOrder:count,doubleImageSize:ds.size,excludedMasks:killed})}if(!remain.size)break;
 }
 results.push({D,reps:R.map(a=>a.map(String)),independent:remain.size===0,remainingMasks:[...remain],rows});
 }}
 return {fibers:byD.size,tripleFibers:[...byD].filter(([d,p])=>p.size>=3).length,tripleTests:results.length,rankThreeCertificates:results.filter(x=>x.independent).length,results};
}
console.log(JSON.stringify(rank3(require('./results.json').seedSummary),null,2));
