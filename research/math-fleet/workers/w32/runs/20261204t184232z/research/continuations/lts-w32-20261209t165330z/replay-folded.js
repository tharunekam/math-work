// Independently expanded dot-product replay. node replay-folded.js folded-lines.json folded-sparse.json
const fs=require('fs');
function replay(inputs){
let results=[],pairs=0,typeChecks=0,coverage=0,witnessLabels=0,witnessEdges=0,formulaChecks=0,distinctConfigs=0;const seen=new Set(),B=BigInt,norm=z=>z[0]**2n+z[1]**2n,dot=(a,b)=>a[0]*b[0]+a[1]*b[1],cross=(a,b)=>a[0]*b[1]-a[1]*b[0],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),assert=(a,m)=>{if(!a)throw Error(m)};
for(let input of inputs){let ps=input.ps.map(B),gs=input.gs.map(z=>z.map(B)),g=input.g.map(B),S=norm(g),P=B(input.P),L=B(input.L),M=B(input.M),Q=B(input.Q);
for(let r of input.out)for(let [mode,o] of [["baseline",{A:r.baseline,stats:r.baseStats}],["best",r.best],["multi",r.bestMulti]]){
if(!o)continue;let pts=o.A.map(c=>c.flatMap((arr,t)=>arr.flatMap(({z,E})=>{let [x,y]=z.map(B);return [[x,y],[-y,x],[-x,-y],[y,-x]].map(z=>({z,E,t}))})));
let n=pts[0].length,keys=pts.map(c=>new Set(c.map(a=>a.z.join(","))));assert(n===o.stats.n&&pts[1].length===n&&keys.every(k=>k.size===n)&&[...keys[0]].every(k=>!keys[1].has(k)),"balanced disjoint");
let sig=pts.map(c=>c.map(a=>a.z.join(",")).sort().join(";")).join("|");if(!seen.has(sig)){seen.add(sig);distinctConfigs++}
let rad=0n;for(let c=0;c<2;c++)for(let a of pts[c]){let z=a.z,nn=norm(z);if(nn>rad)rad=nn;assert((z[0]+z[1]-B(c))%2n===0n,"parity");for(let i=0;i<ps.length;i++){let want=c===0?(i<4?Math.floor(i/2)===Math.floor(a.t/2):Math.floor((i-4)/2)===a.t%2):(i<4?i%2===Math.floor(a.t/2):i%2===a.t%2);
assert((dot(z,gs[i])%ps[i]===0n&&cross(z,gs[i])%ps[i]===0n)===want,"type full");let conj=[gs[i][0],-gs[i][1]];assert((dot(z,conj)%ps[i]===0n&&cross(z,conj)%ps[i]===0n)===a.E.includes(i),"type erase");typeChecks++}}
assert(rad===B(o.stats.rad)&&rad<=B(r.R)&&4n*rad<Q,"radius");
let D=new Set(),cells=Array.from({length:4},()=>Array.from({length:4},()=>new Set())),freq=pts.map(c=>c.map(()=>new Map())),gg=0n;
for(let i=0;i<n;i++)for(let j=0;j<n;j++){let a=pts[0][i],b=pts[1][j],d=norm(a.z)+norm(b.z)-2n*dot(a.z,b.z);D.add(d);cells[a.t][b.t].add(d);gg=gcd(gg,d);for(let h of [2*Math.floor(a.t/2)+Math.floor(b.t/2),4+2*(a.t%2)+b.t%2]){assert(d%ps[h]===0n,"coverage");coverage++}for(let [c,k] of [[0,i],[1,j]]){let f=freq[c][k];f.set(d,(f.get(d)||0)+1)}pairs++}
let fs=freq.map(c=>c.map(m=>[...m.values()].filter(x=>x>=4).length));let stats={K:D.size,pair:cells.map(c=>c.map(s=>s.size)),minPin:Math.min(...freq.flat().map(m=>m.size)),maxFiber:Math.max(...freq.flat().map(m=>Math.max(...m.values()))),pinsWith4:fs.map(a=>a.filter(x=>x).length),pinsWith2Four:fs.map(a=>a.filter(x=>x>=2).length),fourFibers:fs.map(a=>a.reduce((s,x)=>s+x,0))};for(let k of Object.keys(stats))assert(eq(stats[k],o.stats[k]),k);assert(gg===1n,"primitive");
for(let w of o.W??[]){let c=w.c,pin=w.pin.map(B),other=c?P:L,{q,dx,dy}=w.params,t=B(w.params.t),y0=B(w.params.y0),x0=B(w.params.x0),step=B(w.params.step),shift=[M*B(dx),M*B(dy)];
const un=z=>{let a=dot(z,g),b=cross(g,z);assert(a%S===0n&&b%S===0n,"quotient");return [a/S-shift[0],b/S-shift[1]]};
assert(keys[c].has(pin.join(",")),"pin membership");let [a,b]=un(pin),d0=other*other+t*t,s=(a-other*x0-t*y0)/d0;assert(b===0n&&a===other*x0+t*y0+d0*s,"pin formula");
for(let [label,zs] of w.fibers){let ll=B(label);assert(zs.length>=4&&new Set(zs.map(z=>z.join(","))).size===zs.length,"distinct witnesses");for(let raw of zs){let z=raw.map(B);assert(keys[1-c].has(z.join(","))&&norm(pin)+norm(z)-2n*dot(pin,z)===ll,"witness");let [X,Y]=un(z),j=(X-other*x0)/(2n*other*other);assert(X===other*(x0+2n*other*j)&& (Y===other*(y0+2n*t*j)||Y===-other*(y0+2n*t*j)),"line formula");assert(ll===S*d0*(other*other*(2n*j-s)**2n+(y0+t*s)**2n),"square formula");formulaChecks++;witnessEdges++}witnessLabels++}}
results.push({n,mode,...stats})
}}
let synthetic=0,collisionChecks=0;
for(let L=1n;L<=13n;L++)for(let t=-4n;t<=4n;t++)for(let y=-5n;y<=5n;y++)for(let s=-7n;s<=7n;s++)for(let j=-9n;j<=9n;j++){let D=L*L+t*t,X=2n*L*L*j,Y=L*(y+2n*t*j),a=t*y+D*s,v=(a-X)**2n+Y*Y;assert(v===D*(L*L*(2n*j-s)**2n+(y+t*s)**2n),"synthetic formula");let k=s-j;assert(v===(a-2n*L*L*k)**2n+(L*(y+2n*t*k))**2n,"paired collision");synthetic++}
for(let L=2n;L<=11n;L++)for(let t=1n;t<=5n;t++)for(let y=-3n;y<=3n;y++){let labels=new Map();for(let s=-10n;s<=10n;s++)for(let j=-10n;j<=10n;j++){let k=L*L*(2n*j-s)**2n+(y+t*s)**2n;let old=labels.get(k);if(old!==undefined){assert(t*(s-old)*(2n*y+t*(s+old))%(L*L)===0n,"collision congruence");collisionChecks++}else labels.set(k,s)}}
return {results,pairs,distinctConfigs,typeChecks,coverage,witnessLabels,witnessEdges,formulaChecks,synthetic,collisionChecks};
}
console.log(JSON.stringify(replay(process.argv.slice(2).map(f=>JSON.parse(fs.readFileSync(f,'utf8')))),null,2));
