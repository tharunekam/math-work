function replay(data){
 const mod=(x,p)=>(x%p+p)%p,N=(x,y)=>x*x-x*y+y*y;
 const norm=(a,b)=>{let x=BigInt(a[0])-BigInt(b[0]),y=BigInt(a[1])-BigInt(b[1]);return Number(((2n*x-y)**2n+3n*y*y)/4n)};
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function eg(a,b){if(!b)return [Math.abs(a),Math.sign(a),0];let [g,u,v]=eg(b,a%b);return [g,v,u-Math.trunc(a/b)*v]}
 let total={cases:0,mixed:0,controlMixed:0,pairs:0,noInteger:0,localChecks:0,oppositeChecks:0,singletonMismatchPairs:0,strictUpper:0,strictCapped:0,strictEnergy:0,actualCollisions:0},rows=[];
 for(let c of data.cases){
 if(c.failed)continue;
 let {A,B,ps,qs,roots,sets,n,radius2,P}=c;
 let inside=(z,i)=>{let p=ps[i],u=mod(z[0]+roots[i][0]*z[1],p),v=mod(z[0]+roots[i][1]*z[1],p);return sets[i][0].includes(u)!==sets[i][1].includes(v)}
 let tags=z=>ps.map((p,i)=>sets[i][0].includes(mod(z[0]+roots[i][0]*z[1],p))?0:1);
 if(new Set([...A,...B].map(z=>z.join(","))).size!==2*n||[...A,...B].some(z=>ps.some((_,i)=>!inside(z,i))))throw Error("invalid mask");
 if(4*radius2>=P)throw Error("not subperiod");
 let palette=new Set;for(let a of A)for(let b of B)palette.add(norm(a,b));
 let sorted=[...palette].sort((a,b)=>a-b);
 if(JSON.stringify(sorted)!==JSON.stringify(c.palette)||sorted.reduce(gcd,0)!==1)throw Error("palette");
 total.cases++;total.mixed+=n*n;
 // Compact control: radius-ordered points, same sizes, radial split, no optimization.
 let W=[];for(let x=-2*n;x<=2*n;x++)for(let y=-2*n;y<=2*n;y++)W.push([x,y]);
 W.sort((a,b)=>N(...a)-N(...b)||a[0]-b[0]||a[1]-b[1]);W=W.slice(0,2*n);
 let ctrl=new Set;for(let a of W.slice(0,n))for(let b of W.slice(n))ctrl.add(norm(a,b));total.controlMixed+=n*n;
 let dirs=[];
 for(let [pins,targets] of [[A,B],[B,A]]){
 let oldSum=0,newSum=0,exactSum=0,actualSum=0,strict=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 let b=targets[i],d=targets[j],dx=b[0]-d[0],dy=b[1]-d[1],a=2*dx-dy,e=2*dy-dx,k=N(...b)-N(...d);
 let [g,u,v]=eg(a,e);
 let ta=tags(b),td=tags(d);
 let mismatch=ps.some((_,i)=>qs[i]===1&&ta[i]!==td[i]);
 let actual=pins.filter(z=>norm(z,b)===norm(z,d)).length;
 total.pairs++;total.actualCollisions+=actual;actualSum+=actual;
 if(mismatch){total.singletonMismatchPairs++;if(actual)throw Error("singleton collision")}
 if(k%g){total.noInteger++;if(actual)throw Error("noninteger");continue}
 let x0=u*k/g,y0=v*k/g,sx=e/g,sy=-a/g;
 if(a*x0+e*y0!==k||a*sx+e*sy!==0||gcd(sx,sy)!==1)throw Error("line");
 let rad=2*Math.ceil(Math.sqrt(radius2)),lo=-Infinity,hi=Infinity;
 for(let [z,s] of [[x0,sx],[y0,sy]])if(s){let l=(-rad-z)/s,h=(rad-z)/s;lo=Math.max(lo,Math.ceil(Math.min(l,h)));hi=Math.min(hi,Math.floor(Math.max(l,h)))}else if(Math.abs(z)>rad){lo=1;hi=0}
 let ts=[];for(let t=lo;t<=hi;t++)if(N(x0+t*sx,y0+t*sy)<=radius2)ts.push(t);
 if(ts.length&&ts.at(-1)-ts[0]+1!==ts.length)throw Error("noninterval");
 let rs=ps.map((p,i)=>{let count=0;for(let t=0;t<p;t++)if(inside([x0+t*sx,y0+t*sy],i))count++;
 total.localChecks++;if(ta[i]!==td[i]){total.oppositeChecks++;if(count>2*(qs[i]-1))throw Error("opposite cap")}
 return count});
 let len=ts.length,cap=len;
 for(let m=1;m<(1<<ps.length);m++){let D=1,C=1;for(let z=0;z<ps.length;z++)if(m>>z&1){D*=ps[z];C*=rs[z]}cap=Math.min(cap,C*Math.ceil(len/D))}
 let exact=ts.filter(t=>ps.every((_,i)=>inside([x0+t*sx,y0+t*sy],i))).length;
 if(actual>exact||exact>cap||cap>len)throw Error("capacity");
 if(cap<len)total.strictUpper++;
 if(Math.min(n,cap)<Math.min(n,len)){total.strictCapped++;strict++}
 oldSum+=Math.min(n,len);newSum+=Math.min(n,cap);exactSum+=Math.min(n,exact);
 }
 if(newSum<oldSum)total.strictEnergy++;
 let lower=s=>Math.ceil(n*n*n/(n*n+2*s));
 if(lower(newSum)>palette.size||lower(actualSum)>palette.size)throw Error("energy");
 dirs.push({oldSum,newSum,exactSum,actualSum,oldLower:lower(oldSum),newLower:lower(newSum),exactLower:lower(exactSum),actualLower:lower(actualSum),strict});
 }
 rows.push({si:c.si,seed:c.seed,kind:c.kind,n,K:palette.size,control:ctrl.size,radius2,dirs});
 }
 return {total,rows};
}
const fs=require('fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2]||'experiment.json','utf8'))),null,2));
