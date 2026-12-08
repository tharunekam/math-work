function hexagonalPatch(radius){
 const sites=[];for(let x=-radius;x<=radius;x++)for(let y=-radius;y<=radius;y++)if(Math.max(Math.abs(x),Math.abs(y),Math.abs(x+y))<=radius)sites.push([x,y]);
 const norm=([a,b])=>a*a+a*b+b*b,dist=(x,y)=>norm([x[0]-y[0],x[1]-y[1]]);
 const spectrum={},circles=new Map(),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const d=dist(sites[i],sites[j]);spectrum[d]=(spectrum[d]||0)+1;}
 for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const [a,b,c]=[sites[i],sites[j],sites[k]];
   const X=b[0]-a[0],Y=b[1]-a[1],U=c[0]-a[0],V=c[1]-a[1],D=X*V-Y*U;
   if(!D)continue;
   const A=norm(b)-norm(a),B=norm(c)-norm(a),L=A*V-B*Y,M=X*B-U*A,C=D*norm(a)-L*a[0]-M*a[1];
   let g=[D,L,M,C].reduce(gcd,0);if(D<0)g=-g;
   const key=[D,L,M,C].map(n=>n/g).join(",");
   if(!circles.has(key))circles.set(key,sites.map((p,i)=>D*norm(p)-L*p[0]-M*p[1]===C?i:-1).filter(i=>i>=0));
 }
 const maximum=Math.max(...Array.from(circles.values(),v=>v.length));
 return {sites,spectrum,maximum,largestCircles:[...circles].filter(([,v])=>v.length===maximum)};
}
const result=hexagonalPatch(2);if(result.maximum!==6||result.largestCircles.length!==15)throw Error("circle count");console.log(JSON.stringify(result));
