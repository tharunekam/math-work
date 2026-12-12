function experiment(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};const lcm=(a,b)=>a/gcd(a,b)*b;const sq=x=>x*x;
 const seeds=[[2,1],[3,2],[4,1],[5,2],[6,1],[5,4],[7,2]];
 const out=[];let edges=0,quotientChecks=0;
 for(let k=2;k<=7;k++){
 let w=[[1n,0n]];for(const [a,b] of seeds.slice(0,k)){let next=[];for(const [x,y] of w)for(const s of [-1n,1n])next.push([BigInt(a)*x-s*BigInt(b)*y,s*BigInt(b)*x+BigInt(a)*y]);w=next}
 const slopes=[...new Map(w.map(([x,y])=>{x=x<0n?-x:x;y=y<0n?-y:y;let g=gcd(x,y);x/=g;y/=g;return [x+","+y,[y,x]]})).values()].filter(([u,v])=>u>0n&&v>0n);
 for(const m of [2,4,8]){
 const D=slopes.reduce((d,[u,v])=>lcm(d,v),1n);const A=[];for(let j=1n;j<=BigInt(m);j++)for(const [u,v] of slopes)A.push({x:j*D,y:j*u*(D/v),j,u,v});
 let results=[];
 for(const [sx,sy] of [[-1n,1n],[-1n,-1n],[1n,-1n]]){const all=new Set(),pair=new Set();let g=0n,minPin=A.length,maxPin=0;for(let i=0;i<A.length;i++){let row=new Set();const a=A[i];const wa=a.v/gcd(a.j,a.v);for(let t=0;t<A.length;t++){const b=A[t];const d=sq(a.x-sx*b.x)+sq(a.y-sy*b.y);if(!d)throw Error("intersection");let s=d.toString();all.add(s);row.add(s);if(i===t)pair.add(s);g=gcd(g,d);
 // Independent rational expansion using unscaled points.
 const V=a.v*b.v, Y=a.j*a.u*b.v-sy*b.j*b.u*a.v, X=a.j-sx*b.j;
 const num=sq(X*V)+sq(Y), den=sq(V);
 if(num*sq(D)!==d*den)throw Error("rational replay");
 const q=V/gcd(V,Y), v=b.v/gcd(b.j,b.v);
 if(den/gcd(num,den)!==q*q)throw Error("denominator square");
 if(q/gcd(q,wa)!==v/gcd(v,wa))throw Error("excess decoding");
 edges++;quotientChecks++;
 }minPin=Math.min(minPin,row.size);maxPin=Math.max(maxPin,row.size)}results.push({K:all.size,paired:pair.size,minPin,maxPin,gcd:g.toString()})}
 out.push({k,m,slopes:slopes.length,n:A.length,results});
 }}
 return {edges,quotientChecks,cases:out}
}
console.log(JSON.stringify(experiment(),null,2));
