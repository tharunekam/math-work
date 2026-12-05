console.log(JSON.stringify((function audit(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const norm=x=>{let d=x.reduce(gcd,0);return x.map(y=>y/d*(x.find(y=>y!==0)>0?1:-1))};
 const unique=arr=>[...new Map(arr.map(x=>[x.join(','),x])).values()];
 const compare=(a,b)=>a[0]-b[0]||a[1]-b[1];
 const cases=[
 ['primitive-six-four',[[1,13],[1,15],[3,13],[12,2],[12,4],[10,4]],[[0,3],[13,14],[2,3],[2,5],[11,12],[11,14]],4,759],
 ['primitive-six-five',[[0,0],[-13,-9],[-11,-11],[-11,-9],[-11,-7],[-9,-9]],[[-21,-8],[-12,-19],[-12,1],[-10,1],[-1,-10],[-1,-8]],5,2787],
 ['three-value-six',[[1,-11],[0,12],[23,13],[-22,-12],[24,-10],[-23,11]],[[11,24],[-10,-23],[12,1],[-11,0],[13,-22],[-12,23]],3,43]];
 const nlist=[6,7,8,9,10,12,16,18,24],klist=[4,4,5,5,6,6,8,9,12],clist=[68,233,435,739,964,1775,7598,12924,46727];
 for(let i=0;i<nlist.length;i++){let n=nlist[i],a=[],b=[];for(let x=-6;x<=6;x++)for(let y=-6;y<=6;y++)((x+y)%2?b:a).push([x,y]);for(let t of [a,b])t.sort((p,q)=>p[0]**2+p[1]**2-q[0]**2-q[1]**2||compare(p,q));cases.push(['disk-'+n,a.slice(0,n),b.slice(0,n),klist[i],clist[i]])}
 cases.push(['eisenstein-twelve',[[0,0],[1,-2],[1,1],[2,-1],[2,2],[3,-3],[3,0],[4,-2],[4,1],[5,-4],[5,-1],[6,-3]],[[1,-1],[1,0],[2,-2],[2,0],[2,1],[3,-2],[3,-1],[3,1],[4,-3],[4,-1],[4,0],[5,-3]],6,8480]);
 let result=[];
 for(let [name,A,B,expect,expectN] of cases){
   let diff=A.flatMap(a=>B.map(b=>[a[0]-b[0],a[1]-b[1]])),D=unique(diff.map(([x,y])=>[x*x,2*x*y,y*y]));
   let lines=unique(D.flatMap((d,i)=>D.slice(i+1).map(e=>norm([d[0]-e[0],d[1]-e[1],d[2]-e[2]])))).map(([p,q,r])=>[p-r,q,-p-r]).filter(([d,e,f])=>d*d+e*e>f*f);
   // Use Cramer's rule in the trace-normalized affine coordinate plane, not the 3D cross product.
   let G=[[1,0,1]];
   const add=(u,v,z)=>{if(z<0){u=-u;v=-v;z=-z}if(z>0&&u*u+v*v<z*z)G.push(norm([z+u,v,z-u]))};
   for(let i=0;i<lines.length;i++){let [d,e,f]=lines[i];add(d*f,e*f,d*d+e*e);for(let j=i+1;j<lines.length;j++){let [g,h,k]=lines[j];add(f*h-e*k,d*k-f*g,d*h-e*g)}}
   G=unique(G);let score=g=>new Set(D.map(d=>g[0]*d[0]+g[1]*d[1]+g[2]*d[2])).size;
   let best=G.reduce((a,b)=>score(b)<score(a)?b:a,G[0]),k=score(best);
   let h={};for(let [x,y]of diff){let d=best[0]*x*x+2*best[1]*x*y+best[2]*y*y;h[d]=(h[d]||0)+1}
   if(k!==expect||G.length!==expectN||Object.keys(h).length!==k||Object.values(h).reduce((a,b)=>a+b,0)!==A.length*B.length)throw Error(name+" mismatch");
   result.push({name,k,candidates:G.length,best,hist:h})
 }
 return result
})(),null,2));
