function igcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a}

function frac(a,b){if(b<0){a=-a;b=-b}let g=igcd(a,b);return [a/g,b/g]}

function diffs(a){let s=new Set;for(let x of a)for(let y of a)s.add(x-y);return [...s]}

function exhaustive(m,r){const ev=[],od=[],hs=[],he=[];for(let k=0;k<m;k+=2)ev.push(k*k);for(let k=1;k<m;k+=2)od.push(k*k);for(let h=1;h<r;h+=2)he.push(h*h);for(let h=2-r;h<r;h+=2)hs.push(h);
const E=ev.length*he.length,O=od.length*hs.length;const qs=new Map;for(let x of diffs(ev))if(x>0)for(let y of diffs(he))if(y>0){let q=frac(y,x);qs.set(q.join("/"),q)}
let qTest=0,tTest=0,oBelow=0,paletteBelow=0,results=[],actualPairs=0;let odiff=diffs(od);
for(let [a,d] of qs.values()){const es=new Set;for(let x of ev)for(let y of he)es.add(a*x+d*y);if(es.size>=E)continue;qTest++;
const ts=new Map;for(let h of hs)for(let j of hs)if(h<j)for(let x of odiff){let num=a*x+d*(h*h-j*j);if(num<0)continue;let t=frac(num,2*d*(j-h));ts.set(t.join("/"),t)}
tTest+=ts.size;
for(let [u,v] of ts.values()){const os=new Set;let av2=a*v*v;let maxx=od[od.length-1];let maxh=Math.max(Math.abs(v*hs[0]+u),Math.abs(v*hs[hs.length-1]+u));if(!Number.isSafeInteger(av2*maxx+d*maxh*maxh))throw Error("unsafe bound");
let stop=false;for(let x of od){for(let h of hs){os.add(av2*x+d*(v*h+u)**2);if(os.size>=E){stop=true;break}}if(stop)break}if(stop)continue;oBelow++;
const D=new Set(os);for(let e of es)D.add(e*v*v);if(D.size>=E)continue;
paletteBelow++;
// Full direct geometry, including every mixed pair, with exact normalized integer norm values.
let A=[],B=[];for(let j=0;j<m;j++)for(let h=0;h<r;h++)((j+h)%2?B:A).push([j,v*h+u*(j%2)]);
const direct=new Set;for(let [x,y] of A)for(let [xx,yy] of B){direct.add(av2*(x-xx)**2+d*(y-yy)**2);actualPairs++}
if(direct.size!==D.size||[...D].some(x=>!direct.has(x)))throw Error("direct palette mismatch");
results.push({q:[a,d],t:[u,v],K:D.size});
}
}
results.sort((x,y)=>x.K-y.K||x.q[0]/x.q[1]-y.q[0]/y.q[1]||x.t[0]/x.t[1]-y.t[0]/y.t[1]);
return {m,r,n:m*r/2,E,O,qCandidates:qs.size,qTest,tTest,oBelow,paletteBelow,actualPairs,results}
}

function main(){return [[6,6],[8,8],[10,10],[12,12],[14,14],[16,16],[18,18],[8,16],[16,8],[8,24],[24,8],[12,16],[16,12]].map(x=>exhaustive(...x))}
console.log(JSON.stringify(main(),null,2));
