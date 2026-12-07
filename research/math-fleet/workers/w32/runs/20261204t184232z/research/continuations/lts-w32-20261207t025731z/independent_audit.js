function gg(a,b){while(b!==0n){let r=a%b;a=b;b=r;}return a<0n?-a:a}

function primes(lo,hi){let arr=new Uint8Array(hi+1);for(let i=2;i*i<=hi;i++)if(!arr[i])for(let j=i*i;j<=hi;j+=i)arr[j]=1;return Array.from({length:hi-lo+1},(_,i)=>i+lo).filter(x=>x>1&&x%4===1&&!arr[x]);}

function points(A,B,t){return [A.map(([x,y])=>[BigInt(x),BigInt(y)+BigInt(x)*t]),B.map(([u,v])=>[BigInt(u)+t*BigInt(u+v),BigInt(v)+t*BigInt(v-1)])]}

function hist(A,B,t){let [a,b]=points(A,B,t);let h=new Map();for(let [x,y] of a)for(let [u,v] of b){let z=x*x+y*y+u*u+v*v-2n*(x*u+y*v);h.set(z,(h.get(z)||0)+1)}return {h,disjoint:new Set([...a,...b].map(p=>p.join(","))).size===a.length+b.length}}

function audit(data){let tested=0,pairCount=0,gcdBlock=0,seedCount=0,exceptionalRows=[],exceptionalPairRoots=0,exceptions=0,distinctValid=0,necessaryTwoBlocks=0,disjointPositive=0,countsByN={};
for(let r of data){let t=BigInt(r.t),period=BigInt(r.P),{h,disjoint}=hist(r.A,r.B,t);if(!disjoint||h.size!==r.palette||Math.max(...h.values())!==r.maxMultiplicity)throw Error("histogram");let g=0n;for(let z of h.keys())g=gg(g,z);if(g!==1n||t%10n!==0n)throw Error("primitive");let prod=10n;for(let [lo,hi,count] of r.blocks){let ps=primes(lo,hi);if(ps.length!==count)throw Error("prime count");let q=ps.reduce((a,b)=>a*BigInt(b),1n);prod*=q;for(let z of h.keys()){if(gg(z,q)===1n)throw Error("coverage");gcdBlock++;}}if(prod!==period)throw Error("period");pairCount+=r.n*r.n;tested++;
if(r.k!==1)continue;seedCount++;
let sets=[-1n,0n,1n].map(t=>{let [a,b]=points(r.A,r.B,t);return a.flatMap(([x,y])=>b.map(([u,v])=>(x-u)**2n+(y-v)**2n))});
let labels=[...new Set(sets[0].map((v,i)=>[v,sets[1][i],sets[2][i]].join(",")))].map(s=>{let [m,z,p]=s.split(",").map(Number);return [(m+p-2*z)/2,(p-m)/2,z]});
if(labels.length!==r.labels)throw Error("labels");let roots=new Map(),L=labels.length;
for(let i=0;i<L;i++)for(let j=0;j<i;j++){let [a,b,c]=labels[i].map((v,k)=>v-labels[j][k]);let ts=[];if(a===0){if(b!==0&&(-c)%b===0)ts.push(-c/b);}else{let d=b*b-4*a*c;if(d>=0){let s=Math.floor(Math.sqrt(d));if(s*s===d)for(let z of new Set([-b+s,-b-s]))if(z%(2*a)===0)ts.push(z/(2*a));}}for(let t of ts){roots.set(t,(roots.get(t)||0)+1);exceptionalPairRoots++;}}
let best=null, bestPositive=null, localNecessary=0, valid=0, positive=0,minSupport=Infinity;
for(let [t,c] of roots){exceptions++;let vals=new Map();for(let [a,b,d] of labels){let v=a*t*t+b*t+d;vals.set(v,(vals.get(v)||0)+1)}let cp=[...vals.values()].reduce((z,m)=>z+m*(m-1)/2,0);if(cp!==c||cp*2*vals.size<L*(L-vals.size))throw Error("collision energy");let {h,disjoint}=hist(r.A,r.B,BigInt(t));if(h.size!==vals.size)throw Error("real palette");if(!disjoint)continue;valid++;distinctValid++;if(best===null||h.size<best.K)best={t,K:h.size};if(t>0){positive++;disjointPositive++;if(bestPositive===null||h.size<bestPositive.K)bestPositive={t,K:h.size};}
let min=Infinity;for(let z of h.keys()){let m=Number(z);if(!Number.isSafeInteger(m)||m<=0)throw Error("factor range");let ct=0;for(let q=2;q*q<=m;q++)if(m%q===0){if(q%4===1)ct++;while(m%q===0)m/=q;}if(m>1&&m%4===1)ct++;min=Math.min(min,ct)}minSupport=Math.min(minSupport,min);if(min>=2){localNecessary++;necessaryTwoBlocks++;}
}
for(let k=1;k<L;k++){let c=[...roots].filter(([t,e])=>{let v=new Set(labels.map(([a,b,d])=>a*t*t+b*t+d));return v.size<=k}).length;if(c*(L-k)>2*k*(L-1))throw Error("exception bound");}
exceptionalRows.push({n:r.n,mode:r.mode,L,integerExceptionTimes:roots.size,disjoint:valid,positive,best,bestPositive,necessaryTwoBlocks:localNecessary});
}
return {tested,pairCount,gcdBlock,seedCount,exceptionalPairRoots,exceptions,distinctValid,disjointPositive,necessaryTwoBlocks,exceptionalRows}}

const fs=require('fs'); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
