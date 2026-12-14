function audit(data){
 const norm=(x,y)=>((2*x-y)**2+3*y*y)/4,mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):a;
 const insist=(x,s)=>{if(!x)throw Error(s)};let total=0,localChecks=0,rows=[];
 for(let r of data.rows){
  let {A,B,n,ps,qs,roots,sets,palette}=r,W=A.concat(B),ids=W.map(x=>x.join(","));insist(A.length===n&&B.length===n&&new Set(ids).size===2*n,"sizes");
  let L=new Set;
  for(let a of A)for(let b of B){L.add(norm(a[0]-b[0],a[1]-b[1]));total++}
  insist([...L].sort((a,b)=>a-b).join(",")===palette.join(","),"actual labels");
  insist([...L].reduce(gcd,0)===1,"primitive");
  let radius2=Math.max(...W.map(([x,y])=>norm(x,y)));insist(radius2===r.radius2&&4*radius2<r.P,"subperiod");
  let local=[];
  for(let i=0;i<ps.length;i++){
    let p=ps[i],q=qs[i],S=new Set(sets[i][0]),T=new Set(sets[i][1]),adj=Array.from({length:2*p},()=>[]);
    insist(S.size===q&&T.size===q,"width");
    for(let [x,y] of W){let u=mod(x+roots[i][0]*y,p),v=mod(x+roots[i][1]*y,p);insist(S.has(u)!==T.has(v),"exclusive");adj[u].push(p+v);adj[p+v].push(u);localChecks++}
    let visited=new Set,comps=[];
    for(let j=0;j<2*p;j++)if(!visited.has(j)){let stack=[j],a=0,b=0;visited.add(j);while(stack.length){let k=stack.pop();if(k<p)a++;else b++;for(let v of adj[k])if(!visited.has(v)){visited.add(v);stack.push(v)}}comps.push([a,b])}
    // Different exact DP: use both orientation choices and full two-dimensional state sets, including isolates.
    let dp=new Set([0]),width=q+1;
    for(let [a,b] of comps){let next=new Set;for(let z of dp){let x=Math.floor(z/width),y=z%width;if(x+a<=q)next.add((x+a)*width+y);if(y+b<=q)next.add(x*width+y+b)}dp=next}
    insist(dp.has(q*width+q),"DP feasibility");
    insist([...L].some(v=>v%p===0),"active prime");
    local.push({p,components:comps.length,largest:Math.max(...comps.map(([a,b])=>a+b)),reachable:dp.size})
  }
  // Compact control: 2n nearest Eisenstein sites, split by lexicographic x then y.
  let s=Math.ceil(2*Math.sqrt(n))+5,V=[];for(let x=-s;x<=s;x++)for(let y=-s;y<=s;y++)V.push([x,y]);
  V.sort((a,b)=>norm(...a)-norm(...b)||a[0]-b[0]||a[1]-b[1]);V=V.slice(0,2*n);V.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);let C=new Set;for(let a of V.slice(0,n))for(let b of V.slice(n))C.add(norm(a[0]-b[0],a[1]-b[1]));
  rows.push({si:r.si,seed:r.seed,n,K:L.size,initialK:r.initialK,control:C.size,radius2,local});
 }
 return {rows,completeMixedEdges:total,compactControlEdges:total,localChecks};
}
const fs=require('fs'); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
